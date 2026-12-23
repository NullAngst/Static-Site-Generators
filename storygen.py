#!/usr/bin/env python3
"""
StoryGen: a local fiction site generator with a markdown editor and live preview.

Run it:
    python3 storygen.py                opens the last library you used
    python3 storygen.py ~/my-stories   opens (or creates) a library in that folder
    python3 storygen.py --help

It needs Python 3.8 or newer and nothing else (standard library only).
It starts a small web server on 127.0.0.1 and opens the editor in your browser.
The editor uses JavaScript. The sites it generates are HTML and CSS, except that chapter pages
with a chapter sidebar (and every page in Secure portal or Framed) carry a few lines of inline
script that remember "Hide menu" between pages, and the Book layout's Contents dropdown uses it
to close when you click elsewhere. Both still work without it.

It is built for short stories, novellas and serials: one library page, one page per story,
and one page per chapter with the chapter list down the left side.

Folder layout (inside the library folder you choose):
    index.html                      generated library page
    about.html, ...                 generated extra pages
    <story>/index.html              generated story page (cover, blurb, chapter list)
    <story>/<chapter>.html          generated chapters
    genre/<genre>.html              generated genre listings
    style.css                       your stylesheet (edited through "Edit CSS", never overwritten)
    assets/                         covers and other images you add from the editor
    rss, rss.xml                    optional feed of new chapters
    .storygen/                      your markdown sources and settings:
        config.json                 stories, chapter order, settings
        home.md                     the library page introduction
        pages/<slug>.md             extra pages
        stories/<story>/_index.md   a standalone story's text, or a foreword
        stories/<story>/<chapter>.md

You can also write in any editor: drop .md files into a folder under .storygen/stories/
and press "Rescan files". New folders become stories.

Do not hand-edit the generated .html files, they are rewritten on every save.
"""
from __future__ import annotations

import argparse
import copy
import datetime
import email.utils
import ftplib
import json
import mimetypes
import os
import re
import secrets
import shlex
import shutil
import ssl
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import unicodedata
import webbrowser
from html import escape as _escape, unescape as _unescape
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlsplit

APP = "StoryGen"
META_DIR = ".storygen"
TOKEN = secrets.token_urlsafe(24)
LOCK = threading.RLock()
CURRENT = {"site": None}
SERVER = {"httpd": None, "port": 0}
CONFIG_HOME = Path(os.environ.get("XDG_CONFIG_HOME") or (Path.home() / ".config")) / "storygen"
RESERVED_SLUGS = {"index", "style", "assets", "genre", "rss", "sitemap", "robots", "site", "api", "404", "search"}
IMG_EXT = {".png", ".jpg", ".jpeg", ".gif", ".webp", ".svg", ".avif"}
MAX_UPLOAD = 25 * 1024 * 1024
STATUSES = [
    ("draft", "Draft"),
    ("ongoing", "Ongoing"),
    ("hiatus", "On hiatus"),
    ("complete", "Complete"),
]
STATUS_LABELS = dict(STATUSES)


class ApiError(Exception):
    def __init__(self, message, status=400):
        super().__init__(message)
        self.status = status


# ----------------------------------------------------------------------------
# Small helpers
# ----------------------------------------------------------------------------

def esc(s):
    return _escape(s, quote=False)


def attr(s):
    return _escape(s, quote=True)


_ENTITY_AMP = re.compile(r"&(?!#?\w+;)")


def esc_text(s):
    """Escape text but leave existing entities such as &copy; alone."""
    return _ENTITY_AMP.sub("&amp;", s).replace("<", "&lt;").replace(">", "&gt;")


def slugify(s):
    s = unicodedata.normalize("NFKD", str(s)).encode("ascii", "ignore").decode("ascii")
    s = re.sub(r"[^a-z0-9]+", "-", s.lower()).strip("-")
    return s[:80].strip("-")


def write_text(path, text):
    """Write through a hidden temporary file and swap it in, so a reader never sees half a file
    and a publish walking the folder at the same moment never picks the temporary file up."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(".%s.%s.tmp" % (path.name, secrets.token_hex(4)))
    try:
        with open(tmp, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        os.replace(tmp, path)
    except BaseException:
        try:
            tmp.unlink()
        except OSError:
            pass
        raise


def md_files(folder):
    """The .md files directly in a folder, leaving out symlinks. A symlinked folder gives none,
    the same rule publishing and importing follow."""
    if folder.is_symlink() or not folder.is_dir():
        return []
    return [f for f in folder.glob("*.md") if not f.is_symlink() and f.is_file()]


def xml_ok(text):
    """Drop the control characters XML cannot hold in any form. One of them, pasted into a post from a
    terminal or a PDF, would make the whole feed unreadable."""
    return re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f\ufffe\uffff]", "", text)


def read_text(path):
    """A text file, or "" when there is none. Files written outside the editor can start with a byte
    order mark, or come from an older Windows editor and not be UTF-8 at all. Those are read as
    Windows-1252, since one such file must not stop the whole site from opening."""
    try:
        data = path.read_bytes()
    except FileNotFoundError:
        return ""
    try:
        text = data.decode("utf-8-sig")
    except UnicodeDecodeError:
        text = data.decode("cp1252", "replace")
    return text.replace("\r\n", "\n").replace("\r", "\n")


def clean_date(s):
    try:
        return datetime.date.fromisoformat(str(s)[:10]).isoformat()
    except (TypeError, ValueError):
        return datetime.date.today().isoformat()


def nice_date(s):
    d = datetime.date.fromisoformat(clean_date(s))
    return d.strftime("%B ") + str(d.day) + d.strftime(", %Y")


_SCHEME = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:")


def fix_url(url, prefix):
    """Relative URLs written in markdown are relative to the site root.
    Prefix them so they work from pages that live in sub folders."""
    url = str(url).strip()
    if not url:
        return "#"
    low = re.sub(r"[\s\x00-\x1f]+", "", url.lower())
    if low.startswith(("javascript:", "vbscript:", "data:text")):
        return "#"
    if _SCHEME.match(url) or url.startswith(("#", "/", "//", "?")):
        return url
    while url.startswith("./"):
        url = url[2:]
    return prefix + url


def abs_url(site_url, rel):
    """Join a site's base URL with a site-root-relative path. Empty base -> empty (no absolute URL possible)."""
    site_url = str(site_url or "").strip()
    if not site_url:
        return ""
    return site_url.rstrip("/") + "/" + str(rel).lstrip("/")


def resolve_img(site, rel):
    """Absolute URL for a social image path. Relative paths need the site URL; only http(s) absolutes are kept."""
    rel = str(rel or "").strip()
    if not rel:
        return ""
    if _SCHEME.match(rel):
        return rel if re.match(r"^https?://", rel, re.I) else ""
    return abs_url(site.get("url", ""), rel)


# ----------------------------------------------------------------------------
# Markdown
# ----------------------------------------------------------------------------

BLOCK_TAGS = set(
    "div p figure figcaption details summary section article aside header footer nav table "
    "thead tbody tr td th ul ol li dl dt dd h1 h2 h3 h4 h5 h6 blockquote hr iframe video audio "
    "picture source form fieldset legend label input textarea select option button center address".split()
)
INLINE_TAGS = set(
    "a abbr b bdi bdo br cite code data del dfn em i img ins kbd mark q s samp small span strong "
    "sub sup time u var wbr".split()
)

LIST_RE = re.compile(r"^(\s*)([-*+]|\d{1,9}[.)])\s+(.*)$")
HR_RE = re.compile(r"^\s{0,3}([-*_])(?:\s*\1){2,}\s*$")
# (address "title") after a link's text. The address may hold a pair of brackets, as in Foo_(bar).
LINK_TARGET = r'\(\s*<?((?:\([^()\s>]*\)|[^)\s>])+)>?(?:\s+"([^"]*)")?\s*\)'
HEAD_RE = re.compile(r"^\s{0,3}(#{1,6})\s+(.*?)(?:\s+#+)?\s*$")
FENCE_RE = re.compile(r"^\s{0,3}(`{3,}|~{3,})\s*([\w+#.-]*).*$")
QUOTE_RE = re.compile(r"^\s{0,3}>\s?(.*)$")
SEP_RE = re.compile(r"^\s*\|?\s*:?-+:?\s*(\|\s*:?-+:?\s*)*\|?\s*$")
RAW_RE = re.compile(r"^\s{0,3}<(!--|/?([a-zA-Z][\w-]*))")
# Raw HTML inside markdown is passed through an allowlist sanitizer built on html.parser.
# The parser decodes entities in attribute values the same way a browser does, so tricks such as
# href="&#106;avascript:..." are caught. Tags outside the allowlist are dropped (script and style
# lose their contents too), event handler attributes are removed and URLs are checked by scheme.
_SAFE_TAGS = BLOCK_TAGS | INLINE_TAGS | set(
    "pre caption colgroup col tfoot track main small".split()
)
_DROP_CONTENT = {"script", "style", "template", "noscript"}
_URL_ATTRS = {"href", "src", "poster", "action", "formaction", "cite", "data", "background", "longdesc"}
_SAFE_SCHEMES = ("http:", "https:", "mailto:", "tel:")
_ATTR_NAME = re.compile(r"^[a-zA-Z_:][-a-zA-Z0-9_:.]*$")
_BAD_CSS = re.compile(r"expression|javascript|vbscript|behavior|-moz-binding|@import", re.I)


def safe_url(value, prefix, attr_name="href"):
    """Return a URL that is safe to emit, or '#'. Relative URLs get the page prefix."""
    v = str(value or "").strip()
    compact = re.sub(r"[\s\x00-\x1f\x7f]+", "", v).lower()
    if not compact:
        return "#" if attr_name == "href" else ""
    if _SCHEME.match(compact):
        if compact.startswith(_SAFE_SCHEMES):
            return v
        if attr_name in ("src", "poster") and re.match(r"^data:image/(png|jpe?g|gif|webp|avif);", compact):
            return v
        return "#" if attr_name in ("href", "action") else ""
    return fix_url(v, prefix)


def _safe_srcset(value, prefix):
    out = []
    for cand in str(value).split(","):
        bits = cand.strip().split()
        if not bits:
            continue
        url = safe_url(bits[0], prefix, "src")
        if not url or url == "#":
            return ""
        out.append(" ".join([url] + bits[1:]))
    return ", ".join(out)


class _Sanitizer(HTMLParser):
    def __init__(self, prefix):
        super().__init__(convert_charrefs=True)
        self.prefix = prefix
        self.out = []
        self.skip = 0

    def _attrs(self, attrs):
        parts = []
        for name, value in attrs:
            name = (name or "").lower()
            if not _ATTR_NAME.match(name) or name.startswith("on") or name in ("srcdoc", "formaction"):
                continue
            if value is None:
                parts.append(" " + name)
                continue
            if name in _URL_ATTRS or name.endswith(":href"):
                value = safe_url(value, self.prefix, name)
                if not value:
                    continue
            elif name == "srcset":
                value = _safe_srcset(value, self.prefix)
                if not value:
                    continue
            elif name == "style":
                if _BAD_CSS.search(re.sub(r"/\*.*?\*/|\\", "", value, flags=re.S)):
                    continue
            parts.append(' %s="%s"' % (name, attr(value)))
        return "".join(parts)

    def handle_starttag(self, tag, attrs):
        if tag in _DROP_CONTENT:
            self.skip += 1
            return
        if self.skip or tag not in _SAFE_TAGS:
            return
        self.out.append("<%s%s>" % (tag, self._attrs(attrs)))

    def handle_startendtag(self, tag, attrs):
        if self.skip or tag not in _SAFE_TAGS:
            return
        self.out.append("<%s%s>" % (tag, self._attrs(attrs)))

    def handle_endtag(self, tag):
        if tag in _DROP_CONTENT:
            self.skip = max(0, self.skip - 1)
            return
        if self.skip or tag not in _SAFE_TAGS:
            return
        self.out.append("</%s>" % tag)

    def handle_data(self, data):
        if not self.skip:
            self.out.append(esc(data))

    # comments, doctype, processing instructions and CDATA are dropped
    def handle_comment(self, data):
        pass

    def handle_decl(self, decl):
        pass

    def handle_pi(self, data):
        pass

    def unknown_decl(self, data):
        pass


def sanitize_html(s, prefix=""):
    p = _Sanitizer(prefix)
    try:
        p.feed(s)
        p.close()
    except Exception:  # malformed input: fall back to showing it as text
        return esc(s)
    return "".join(p.out)


class Markdown:
    def __init__(self, prefix=""):
        self.prefix = prefix
        self.ids = {}

    # ---- entry points
    def render(self, text):
        text = text.replace("\r\n", "\n").replace("\r", "\n").replace("\x00", "").expandtabs(4)
        return self.blocks(text.split("\n"))

    def raw(self, s):
        return sanitize_html(s, self.prefix)

    # ---- blocks
    def unique_id(self, text):
        base = slugify(re.sub(r"<[^>]+>", "", text)) or "section"
        hid, n = base, 0
        while hid in self.ids:
            n += 1
            hid = "%s-%d" % (base, n)
        self.ids[hid] = True
        return hid

    def starts_block(self, line, para=False):
        if FENCE_RE.match(line) or HEAD_RE.match(line) or HR_RE.match(line) or QUOTE_RE.match(line):
            return True
        m = LIST_RE.match(line)
        if m:
            if not para:
                return True
            marker = m.group(2)
            return (not marker[0].isdigit()) or marker[:-1] == "1"
        m = RAW_RE.match(line)
        if m and (m.group(1) == "!--" or (m.group(2) or "").lower() in BLOCK_TAGS):
            return True
        return False

    def blocks(self, lines):
        out = []
        i, n = 0, len(lines)
        while i < n:
            line = lines[i]
            if not line.strip():
                i += 1
                continue

            m = FENCE_RE.match(line)
            if m:
                fence, lang = m.group(1), m.group(2)
                i += 1
                buf = []
                while i < n:
                    s = lines[i].strip()
                    if s.startswith(fence) and set(s) <= set(fence[0]):
                        break
                    buf.append(lines[i])
                    i += 1
                i += 1
                cls = ' class="language-%s"' % attr(lang) if lang else ""
                out.append("<pre><code%s>%s</code></pre>" % (cls, esc("\n".join(buf))))
                continue

            m = HEAD_RE.match(line)
            if m:
                level, text = len(m.group(1)), m.group(2)
                out.append('<h%d id="%s">%s</h%d>' % (level, self.unique_id(text), self.inline(text), level))
                i += 1
                continue

            if HR_RE.match(line):
                out.append("<hr>")
                i += 1
                continue

            if QUOTE_RE.match(line):
                buf = []
                while i < n and QUOTE_RE.match(lines[i]):
                    buf.append(QUOTE_RE.match(lines[i]).group(1))
                    i += 1
                out.append("<blockquote>\n%s\n</blockquote>" % self.blocks(buf))
                continue

            if LIST_RE.match(line):
                html_, i = self.list_block(lines, i)
                out.append(html_)
                continue

            m = RAW_RE.match(line)
            if m and (m.group(1) == "!--" or (m.group(2) or "").lower() in BLOCK_TAGS):
                buf = []
                while i < n and lines[i].strip():
                    buf.append(lines[i])
                    i += 1
                out.append(self.raw("\n".join(buf)))
                continue

            if "|" in line and i + 1 < n and SEP_RE.match(lines[i + 1]):
                html_, i = self.table(lines, i)
                out.append(html_)
                continue

            buf = []
            while i < n and lines[i].strip() and (not buf or not self.starts_block(lines[i], True)):
                buf.append(lines[i].lstrip())
                i += 1
            text = "\n".join(buf).strip()
            html_ = self.inline(text)
            html_ = re.sub(r"(?: {2,}|\\)\n", "<br>\n", html_)
            out.append("<p>%s</p>" % html_)
        return "\n".join(out)

    def list_block(self, lines, i):
        n = len(lines)
        m = LIST_RE.match(lines[i])
        base = len(m.group(1))
        ordered = m.group(2)[0].isdigit()
        start = int(m.group(2)[:-1]) if ordered else 1
        items = []
        loose = False

        def is_sibling(line, mm):
            # A rule such as * * * looks like one more bullet, but it ends the list.
            return (bool(mm) and not HR_RE.match(line) and len(mm.group(1)) == base
                    and mm.group(2)[0].isdigit() == ordered)

        while i < n:
            line = lines[i]
            if not line.strip():
                j = i
                while j < n and not lines[j].strip():
                    j += 1
                if j >= n:
                    break
                nxt = lines[j]
                ind = len(nxt) - len(nxt.lstrip())
                if is_sibling(nxt, LIST_RE.match(nxt)):
                    loose = True
                    i = j
                    continue
                if ind > base and items:
                    items[-1]["lines"].extend([""] * (j - i))
                    i = j
                    continue
                break
            m = LIST_RE.match(line)
            ind = len(line) - len(line.lstrip())
            if is_sibling(line, m):
                items.append({"first": m.group(3), "width": base + len(m.group(2)) + 1, "lines": []})
                i += 1
                continue
            if ind > base and items:
                strip = min(ind, items[-1]["width"])
                items[-1]["lines"].append(line[strip:])
                i += 1
                continue
            if m:
                break
            if items and lines[i - 1].strip() and not self.starts_block(line, True):
                items[-1]["lines"].append(line.lstrip())
                i += 1
                continue
            break

        if any("" in it["lines"] for it in items):
            loose = True
        rendered = []
        for it in items:
            content = [it["first"]] + it["lines"]
            task, cls = "", ""
            tm = re.match(r"^\[( |x|X)\]\s+(.*)$", content[0])
            if tm:
                task = '<input type="checkbox" disabled%s> ' % (" checked" if tm.group(1) != " " else "")
                content[0] = tm.group(2)
                cls = ' class="task-item"'
            inner = self.blocks(content)
            if not loose:
                inner = re.sub(r"^<p>(.*?)</p>", r"\1", inner, count=1, flags=re.S)
            rendered.append("<li%s>%s%s</li>" % (cls, task, inner))
        tag = "ol" if ordered else "ul"
        start_attr = ' start="%d"' % start if ordered and start != 1 else ""
        return "<%s%s>\n%s\n</%s>" % (tag, start_attr, "\n".join(rendered), tag), i

    def table(self, lines, i):
        def cells(row):
            row = row.strip()
            if row.startswith("|"):
                row = row[1:]
            if row.endswith("|") and not row.endswith("\\|"):
                row = row[:-1]
            return [c.strip().replace("\\|", "|") for c in re.split(r"(?<!\\)\|", row)]

        head = cells(lines[i])
        aligns = []
        for c in cells(lines[i + 1]):
            left, right = c.startswith(":"), c.endswith(":")
            aligns.append("center" if left and right else "right" if right else "left" if left else "")
        i += 2
        rows = []
        while i < len(lines) and lines[i].strip() and "|" in lines[i]:
            rows.append(cells(lines[i]))
            i += 1

        def cell(tag, text, k):
            a = aligns[k] if k < len(aligns) else ""
            style = ' style="text-align:%s"' % a if a else ""
            return "<%s%s>%s</%s>" % (tag, style, self.inline(text), tag)

        out = ['<div class="table-wrap">', "<table>", "<thead>"]
        out.append("<tr>" + "".join(cell("th", c, k) for k, c in enumerate(head)) + "</tr>")
        out += ["</thead>", "<tbody>"]
        for r in rows:
            out.append("<tr>" + "".join(cell("td", c, k) for k, c in enumerate(r)) + "</tr>")
        out += ["</tbody>", "</table>", "</div>"]
        return "\n".join(out), i

    # ---- inline
    def inline(self, text):
        stash = []
        out = self._inline(text.replace("\x00", ""), stash)
        for _ in range(10):
            if "\x00" not in out:
                break
            out = re.sub(r"\x00(\d+)\x00", lambda m: stash[int(m.group(1))], out)
        return out

    def _inline(self, text, stash):
        def keep(s):
            stash.append(s)
            return "\x00%d\x00" % (len(stash) - 1)

        def plain(s):
            """Text on its way into an attribute, with stashed code spans and escapes put back as bare
            characters. Left in, they would be restored after the attribute was escaped, and a quote
            inside one could close it and add attributes the sanitizer never saw."""
            while "\x00" in s:
                s = re.sub(r"\x00(\d+)\x00", lambda m: _unescape(re.sub(r"<[^>]+>", "", stash[int(m.group(1))])), s)
            return s

        # code spans
        text = re.sub(r"(`+)(.+?)\1", lambda m: keep("<code>%s</code>" % esc(m.group(2).strip())), text, flags=re.S)
        # backslash escapes
        text = re.sub(r"\\([\\`*_{}\[\]()#+.!|~<>-])", lambda m: keep(esc(m.group(1))), text)
        # autolinks
        text = re.sub(
            r"<((?:https?://|mailto:)[^\s<>]+)>",
            lambda m: keep('<a href="%s">%s</a>' % (attr(plain(m.group(1))), esc(plain(m.group(1))))),
            text,
        )

        # inline html (whitelisted tags only)
        def tag(m):
            if m.group(1).lower() in INLINE_TAGS:
                return keep(self.raw(plain(m.group(0))))
            return m.group(0)

        text = re.sub(r"</?([a-zA-Z][\w-]*)(?:\s[^<>]*)?/?>", tag, text)

        # images
        def img(m):
            title = ' title="%s"' % attr(plain(m.group(3))) if m.group(3) else ""
            return keep('<img src="%s" alt="%s"%s loading="lazy">'
                        % (attr(fix_url(plain(m.group(2)), self.prefix)), attr(plain(m.group(1))), title))

        text = re.sub(r'!\[([^\]]*)\]' + LINK_TARGET, img, text)

        # links
        def link(m):
            title = ' title="%s"' % attr(plain(m.group(3))) if m.group(3) else ""
            inner = self._inline(m.group(1), stash)
            return keep('<a href="%s"%s>%s</a>' % (attr(fix_url(plain(m.group(2)), self.prefix)), title, inner))

        text = re.sub(r'\[([^\]]+)\]' + LINK_TARGET, link, text)

        text = esc_text(text)
        text = re.sub(r"\*\*\*(?=\S)(.+?)(?<=\S)\*\*\*", r"<strong><em>\1</em></strong>", text, flags=re.S)
        text = re.sub(r"\*\*(?=\S)(.+?)(?<=\S)\*\*", r"<strong>\1</strong>", text, flags=re.S)
        text = re.sub(r"(?<!\w)__(?=\S)(.+?)(?<=\S)__(?!\w)", r"<strong>\1</strong>", text, flags=re.S)
        text = re.sub(r"\*(?=[^\s*])(.+?)(?<=[^\s*])\*", r"<em>\1</em>", text, flags=re.S)
        text = re.sub(r"(?<!\w)_(?=[^\s_])(.+?)(?<=[^\s_])_(?!\w)", r"<em>\1</em>", text, flags=re.S)
        text = re.sub(r"~~(?=\S)(.+?)(?<=\S)~~", r"<del>\1</del>", text, flags=re.S)
        return text


def auto_summary(html_):
    m = re.search(r"<p>(.*?)</p>", html_, re.S)
    if not m:
        return ""
    t = re.sub(r"\s+", " ", _unescape(re.sub(r"<[^>]+>", "", m.group(1)))).strip()
    return t if len(t) <= 200 else t[:197].rsplit(" ", 1)[0] + "..."


# ----------------------------------------------------------------------------
# Themes and CSS
# ----------------------------------------------------------------------------

FONT_SANS = 'system-ui, -apple-system, "Segoe UI", Roboto, "Helvetica Neue", Arial, sans-serif'
FONT_SERIF = 'Georgia, "Iowan Old Style", "Palatino Linotype", Palatino, "Times New Roman", serif'
FONT_MONO = 'ui-monospace, "SF Mono", "Cascadia Code", Menlo, Consolas, "DejaVu Sans Mono", monospace'
FONT_BOOK = '"Iowan Old Style", "Palatino Linotype", Palatino, "Book Antiqua", Georgia, serif'

# Every palette from SiteForge: the Site, Wiki and Reading groups. Values are the same ones
# SiteForge uses, so a palette looks the same in all four tools. This tool's own group keeps its
# short ids (the ones older versions used); the other groups keep SiteForge's ids.
# heading-transform and letter-spacing are applied by layout.css.
ALL_THEMES = {
    "site-clean": ("Clean light", "Site", {"bg": "#f6f7f9", "bg-image": "none", "surface": "#ffffff", "surface-opacity": "1", "text": "#1f2328", "muted": "#59636e", "accent": "#0b5fd6", "border": "#d5dbe3", "code-bg": "#f6f7f9", "header-bg": "#ffffff", "header-text": "#1f2328", "sidebar-bg": "#f6f7f9", "sidebar-text": "#1f2328", "sidebar-active": "#d5dbe3", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "17px", "line-height": "1.65", "max-width": "46rem", "measure": "46rem", "sidebar-width": "16rem", "radius": "8px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "site-midnight": ("Midnight", "Site", {"bg": "#0e1116", "bg-image": "none", "surface": "#161b22", "surface-opacity": "1", "text": "#e6edf3", "muted": "#9aa4b2", "accent": "#6cb0ff", "border": "#2b3340", "code-bg": "#0e1116", "header-bg": "#161b22", "header-text": "#e6edf3", "sidebar-bg": "#0e1116", "sidebar-text": "#e6edf3", "sidebar-active": "#2b3340", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "17px", "line-height": "1.65", "max-width": "46rem", "measure": "46rem", "sidebar-width": "16rem", "radius": "8px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "site-terminal": ("Terminal", "Site", {"bg": "#020403", "bg-image": "none", "surface": "#06100a", "surface-opacity": "0.88", "text": "#3dff7a", "muted": "#22b555", "accent": "#b6ffcb", "border": "#146b31", "code-bg": "#020403", "header-bg": "#06100a", "header-text": "#3dff7a", "sidebar-bg": "#020403", "sidebar-text": "#3dff7a", "sidebar-active": "#146b31", "font-body": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "font-heading": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "font-ui": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "16px", "line-height": "1.7", "max-width": "52rem", "measure": "52rem", "sidebar-width": "16rem", "radius": "0px", "heading-weight": "700", "heading-transform": "uppercase", "letter-spacing": "0.05em", "dropcap-size": "3.1em"}),
    "site-paper": ("Paper", "Site", {"bg": "#e9e6dc", "bg-image": "none", "surface": "#f7f4ea", "surface-opacity": "1", "text": "#2b2a26", "muted": "#6d6a5e", "accent": "#1d5c63", "border": "#cfcabb", "code-bg": "#e9e6dc", "header-bg": "#f7f4ea", "header-text": "#2b2a26", "sidebar-bg": "#e9e6dc", "sidebar-text": "#2b2a26", "sidebar-active": "#cfcabb", "font-body": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-heading": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-ui": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "19px", "line-height": "1.75", "max-width": "42rem", "measure": "42rem", "sidebar-width": "16rem", "radius": "3px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "site-nord": ("Nord", "Site", {"bg": "#2e3440", "bg-image": "none", "surface": "#3b4252", "surface-opacity": "1", "text": "#eceff4", "muted": "#a7b1c4", "accent": "#88c0d0", "border": "#4c566a", "code-bg": "#2e3440", "header-bg": "#3b4252", "header-text": "#eceff4", "sidebar-bg": "#2e3440", "sidebar-text": "#eceff4", "sidebar-active": "#4c566a", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "17px", "line-height": "1.65", "max-width": "46rem", "measure": "46rem", "sidebar-width": "16rem", "radius": "6px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "site-neon": ("Neon night", "Site", {"bg": "#0b0016", "bg-image": "none", "surface": "#150029", "surface-opacity": "0.9", "text": "#f3e8ff", "muted": "#b491ff", "accent": "#19f0ff", "border": "#6a1fd0", "code-bg": "#0b0016", "header-bg": "#150029", "header-text": "#f3e8ff", "sidebar-bg": "#0b0016", "sidebar-text": "#f3e8ff", "sidebar-active": "#6a1fd0", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "17px", "line-height": "1.65", "max-width": "46rem", "measure": "46rem", "sidebar-width": "16rem", "radius": "2px", "heading-weight": "700", "heading-transform": "uppercase", "letter-spacing": "0.06em", "dropcap-size": "3.1em"}),
    "site-solarized": ("Solarized light", "Site", {"bg": "#fdf6e3", "bg-image": "none", "surface": "#fffbee", "surface-opacity": "1", "text": "#4b5f66", "muted": "#7a8b90", "accent": "#1f78b4", "border": "#e6dcbc", "code-bg": "#fdf6e3", "header-bg": "#fffbee", "header-text": "#4b5f66", "sidebar-bg": "#fdf6e3", "sidebar-text": "#4b5f66", "sidebar-active": "#e6dcbc", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "17px", "line-height": "1.65", "max-width": "46rem", "measure": "46rem", "sidebar-width": "16rem", "radius": "8px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "site-minimal": ("Minimal serif", "Site", {"bg": "#ffffff", "bg-image": "none", "surface": "#ffffff", "surface-opacity": "1", "text": "#151515", "muted": "#666666", "accent": "#151515", "border": "#e2e2e2", "code-bg": "#ffffff", "header-bg": "#ffffff", "header-text": "#151515", "sidebar-bg": "#ffffff", "sidebar-text": "#151515", "sidebar-active": "#e2e2e2", "font-body": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "19px", "line-height": "1.75", "max-width": "38rem", "measure": "38rem", "sidebar-width": "16rem", "radius": "0px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "wiki-clean": ("Clean light", "Wiki", {"bg": "#f6f7f9", "bg-image": "none", "surface": "#ffffff", "surface-opacity": "1", "text": "#1f2328", "muted": "#5b6470", "accent": "#0b5fd6", "border": "#d8dde4", "code-bg": "#f2f4f7", "header-bg": "#ffffff", "header-text": "#1f2328", "sidebar-bg": "#f0f2f5", "sidebar-text": "#1f2328", "sidebar-active": "#e1e7f0", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "16px", "line-height": "1.65", "max-width": "48rem", "measure": "36rem", "sidebar-width": "17rem", "radius": "6px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "wiki-classic": ("Classic wiki", "Wiki", {"bg": "#f8f9fa", "bg-image": "none", "surface": "#ffffff", "surface-opacity": "1", "text": "#202122", "muted": "#54595d", "accent": "#3366cc", "border": "#c8ccd1", "code-bg": "#f8f9fa", "header-bg": "#ffffff", "header-text": "#202122", "sidebar-bg": "#f8f9fa", "sidebar-text": "#202122", "sidebar-active": "#eaecf0", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "16px", "line-height": "1.65", "max-width": "48rem", "measure": "36rem", "sidebar-width": "17rem", "radius": "2px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "wiki-slate": ("Slate dark", "Wiki", {"bg": "#0f141b", "bg-image": "none", "surface": "#151b24", "surface-opacity": "1", "text": "#dde3ea", "muted": "#95a1b1", "accent": "#7aa7ff", "border": "#263041", "code-bg": "#0b1017", "header-bg": "#111720", "header-text": "#e8edf3", "sidebar-bg": "#111720", "sidebar-text": "#cfd7e2", "sidebar-active": "#1d2635", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "16px", "line-height": "1.65", "max-width": "48rem", "measure": "36rem", "sidebar-width": "17rem", "radius": "6px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "wiki-nord": ("Nord", "Wiki", {"bg": "#2e3440", "bg-image": "none", "surface": "#3b4252", "surface-opacity": "1", "text": "#eceff4", "muted": "#b0b8c8", "accent": "#88c0d0", "border": "#4c566a", "code-bg": "#2e3440", "header-bg": "#2e3440", "header-text": "#eceff4", "sidebar-bg": "#353c4a", "sidebar-text": "#e5e9f0", "sidebar-active": "#434c5e", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "16px", "line-height": "1.65", "max-width": "48rem", "measure": "36rem", "sidebar-width": "17rem", "radius": "6px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "wiki-gruvbox": ("Gruvbox dark", "Wiki", {"bg": "#1d2021", "bg-image": "none", "surface": "#282828", "surface-opacity": "1", "text": "#ebdbb2", "muted": "#b0a391", "accent": "#fabd2f", "border": "#3c3836", "code-bg": "#1d2021", "header-bg": "#1d2021", "header-text": "#ebdbb2", "sidebar-bg": "#202324", "sidebar-text": "#d5c4a1", "sidebar-active": "#3c3836", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "16px", "line-height": "1.65", "max-width": "48rem", "measure": "36rem", "sidebar-width": "17rem", "radius": "3px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "wiki-dracula": ("Dracula", "Wiki", {"bg": "#21222c", "bg-image": "none", "surface": "#282a36", "surface-opacity": "1", "text": "#f8f8f2", "muted": "#a4abcc", "accent": "#bd93f9", "border": "#3a3d4e", "code-bg": "#1e1f29", "header-bg": "#21222c", "header-text": "#f8f8f2", "sidebar-bg": "#242631", "sidebar-text": "#e6e6f0", "sidebar-active": "#363949", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "16px", "line-height": "1.65", "max-width": "48rem", "measure": "36rem", "sidebar-width": "17rem", "radius": "6px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "wiki-solarized": ("Solarized light", "Wiki", {"bg": "#fdf6e3", "bg-image": "none", "surface": "#fffbef", "surface-opacity": "1", "text": "#3c4d54", "muted": "#687b82", "accent": "#1f6fb2", "border": "#e4dcc2", "code-bg": "#f5eed8", "header-bg": "#fdf6e3", "header-text": "#3c4d54", "sidebar-bg": "#f6efd9", "sidebar-text": "#3c4d54", "sidebar-active": "#ebe2c4", "font-body": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "16px", "line-height": "1.65", "max-width": "48rem", "measure": "36rem", "sidebar-width": "17rem", "radius": "6px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "wiki-paper": ("Paper", "Wiki", {"bg": "#ebe7dc", "bg-image": "none", "surface": "#f8f5ec", "surface-opacity": "1", "text": "#2b2a26", "muted": "#66635a", "accent": "#1d5c63", "border": "#d3cdbd", "code-bg": "#efeadf", "header-bg": "#f8f5ec", "header-text": "#2b2a26", "sidebar-bg": "#efeadf", "sidebar-text": "#2b2a26", "sidebar-active": "#e1dbc9", "font-body": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-heading": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-ui": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "17px", "line-height": "1.7", "max-width": "48rem", "measure": "36rem", "sidebar-width": "17rem", "radius": "6px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "wiki-terminal": ("Terminal", "Wiki", {"bg": "#050805", "bg-image": "none", "surface": "#0a100a", "surface-opacity": "1", "text": "#3dff7a", "muted": "#2fc862", "accent": "#b6ffcb", "border": "#145c2c", "code-bg": "#030503", "header-bg": "#050805", "header-text": "#3dff7a", "sidebar-bg": "#070b07", "sidebar-text": "#3dff7a", "sidebar-active": "#0f2414", "font-body": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "font-heading": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "font-ui": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "15px", "line-height": "1.65", "max-width": "48rem", "measure": "36rem", "sidebar-width": "17rem", "radius": "0px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "book-paperback": ("Paperback", "Reading", {"bg": "#f3f1ec", "bg-image": "none", "surface": "#fffdf8", "surface-opacity": "1", "text": "#23201b", "muted": "#6b655c", "accent": "#8a5a2b", "border": "#ddd6c8", "code-bg": "#efeadf", "header-bg": "#fffdf8", "header-text": "#23201b", "sidebar-bg": "#f3f1ec", "sidebar-text": "#3a352d", "sidebar-active": "#e6e0d2", "font-body": "\"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Book Antiqua\", Georgia, serif", "font-heading": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "18px", "line-height": "1.75", "max-width": "44rem", "measure": "34rem", "sidebar-width": "16rem", "radius": "4px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "book-night": ("Night reading", "Reading", {"bg": "#14161a", "bg-image": "none", "surface": "#1a1d22", "surface-opacity": "1", "text": "#ddd8cf", "muted": "#9a948a", "accent": "#d3a06a", "border": "#2c3139", "code-bg": "#101317", "header-bg": "#14161a", "header-text": "#ddd8cf", "sidebar-bg": "#171a1f", "sidebar-text": "#c9c3ba", "sidebar-active": "#232830", "font-body": "\"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Book Antiqua\", Georgia, serif", "font-heading": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "18px", "line-height": "1.75", "max-width": "44rem", "measure": "34rem", "sidebar-width": "16rem", "radius": "4px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "book-parchment": ("Parchment", "Reading", {"bg": "#e7dec7", "bg-image": "none", "surface": "#f6efdc", "surface-opacity": "1", "text": "#2f2a20", "muted": "#6d6552", "accent": "#7a5230", "border": "#d0c4a4", "code-bg": "#e9e0c6", "header-bg": "#f6efdc", "header-text": "#2f2a20", "sidebar-bg": "#ebe2cc", "sidebar-text": "#3a3427", "sidebar-active": "#ded3b6", "font-body": "\"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Book Antiqua\", Georgia, serif", "font-heading": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "19px", "line-height": "1.8", "max-width": "44rem", "measure": "34rem", "sidebar-width": "16rem", "radius": "4px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "book-manuscript": ("Manuscript", "Reading", {"bg": "#ffffff", "bg-image": "none", "surface": "#ffffff", "surface-opacity": "1", "text": "#111111", "muted": "#555555", "accent": "#222222", "border": "#cccccc", "code-bg": "#f4f4f4", "header-bg": "#ffffff", "header-text": "#111111", "sidebar-bg": "#f4f4f4", "sidebar-text": "#222222", "sidebar-active": "#e6e6e6", "font-body": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "font-heading": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "16px", "line-height": "2", "max-width": "44rem", "measure": "36rem", "sidebar-width": "16rem", "radius": "0px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "1em"}),
    "book-ink": ("Ink on white", "Reading", {"bg": "#ffffff", "bg-image": "none", "surface": "#ffffff", "surface-opacity": "1", "text": "#16181d", "muted": "#5f646e", "accent": "#1b3f8b", "border": "#e2e4e8", "code-bg": "#f4f5f7", "header-bg": "#ffffff", "header-text": "#16181d", "sidebar-bg": "#f7f8fa", "sidebar-text": "#31353d", "sidebar-active": "#eaecf1", "font-body": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-heading": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "18px", "line-height": "1.75", "max-width": "44rem", "measure": "34rem", "sidebar-width": "16rem", "radius": "2px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "book-midnight": ("Midnight blue", "Reading", {"bg": "#0f1420", "bg-image": "none", "surface": "#161d2b", "surface-opacity": "1", "text": "#e3e8f2", "muted": "#98a2b6", "accent": "#8fb3ff", "border": "#27324a", "code-bg": "#0b101a", "header-bg": "#0f1420", "header-text": "#e3e8f2", "sidebar-bg": "#131a28", "sidebar-text": "#ccd4e3", "sidebar-active": "#1f2839", "font-body": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-heading": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "18px", "line-height": "1.75", "max-width": "44rem", "measure": "34rem", "sidebar-width": "16rem", "radius": "4px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "book-sepia": ("Sepia", "Reading", {"bg": "#efe3d0", "bg-image": "none", "surface": "#f9f0e1", "surface-opacity": "1", "text": "#3b2f22", "muted": "#7b6a55", "accent": "#9a4f24", "border": "#dac9ae", "code-bg": "#eadcc4", "header-bg": "#f9f0e1", "header-text": "#3b2f22", "sidebar-bg": "#ecdfca", "sidebar-text": "#453726", "sidebar-active": "#e0cfb2", "font-body": "\"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Book Antiqua\", Georgia, serif", "font-heading": "Georgia, \"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Times New Roman\", serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "18px", "line-height": "1.75", "max-width": "44rem", "measure": "34rem", "sidebar-width": "16rem", "radius": "4px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "book-noir": ("Noir", "Reading", {"bg": "#0c0c0d", "bg-image": "none", "surface": "#141415", "surface-opacity": "1", "text": "#e8e6e3", "muted": "#8e8b86", "accent": "#c3453b", "border": "#27272a", "code-bg": "#0a0a0b", "header-bg": "#0c0c0d", "header-text": "#e8e6e3", "sidebar-bg": "#0f0f10", "sidebar-text": "#cfcdc9", "sidebar-active": "#1d1d20", "font-body": "\"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Book Antiqua\", Georgia, serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "18px", "line-height": "1.75", "max-width": "44rem", "measure": "34rem", "sidebar-width": "16rem", "radius": "0px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
    "book-pulp": ("Pulp", "Reading", {"bg": "#1b1712", "bg-image": "none", "surface": "#241e17", "surface-opacity": "1", "text": "#f2e6d2", "muted": "#b3a48c", "accent": "#e0a63c", "border": "#3a3126", "code-bg": "#171310", "header-bg": "#1b1712", "header-text": "#f2e6d2", "sidebar-bg": "#1f1a14", "sidebar-text": "#e2d6c0", "sidebar-active": "#312819", "font-body": "\"Iowan Old Style\", \"Palatino Linotype\", Palatino, \"Book Antiqua\", Georgia, serif", "font-heading": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-ui": "system-ui, -apple-system, \"Segoe UI\", Roboto, \"Helvetica Neue\", Arial, sans-serif", "font-mono": "ui-monospace, \"SF Mono\", \"Cascadia Code\", Menlo, Consolas, \"DejaVu Sans Mono\", monospace", "base-size": "18px", "line-height": "1.75", "max-width": "44rem", "measure": "34rem", "sidebar-width": "16rem", "radius": "4px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.4em"}),
    "retro-portal": ("Secure portal", "Retro", {"bg": "#141414", "bg-image": "none", "surface": "#050505", "surface-opacity": "1", "text": "#c0c0c0", "muted": "#808080", "accent": "#6699ff", "border": "#555555", "code-bg": "#000000", "header-bg": "#0a0a0a", "header-text": "#e8e8e8", "sidebar-bg": "#0b0b12", "sidebar-text": "#c0c0c0", "sidebar-active": "#1a1a26", "font-body": "\"Times New Roman\", Times, serif", "font-heading": "Arial, Helvetica, sans-serif", "font-ui": "Verdana, Geneva, Arial, sans-serif", "font-mono": "\"Courier New\", Courier, monospace", "base-size": "16px", "line-height": "1.45", "max-width": "46rem", "measure": "38rem", "sidebar-width": "15rem", "radius": "0px", "heading-weight": "700", "heading-transform": "none", "letter-spacing": "0", "dropcap-size": "3.1em"}),
}
OWN_GROUP = 'Reading'
GROUP_ORDER = [OWN_GROUP] + [g for g in ("Site", "Wiki", "Reading", "Retro") if g != OWN_GROUP]
VAR_ORDER = ['bg', 'surface', 'text', 'muted', 'accent', 'border', 'header-bg', 'header-text', 'sidebar-bg', 'sidebar-text', 'sidebar-active', 'code-bg', 'font-body', 'font-heading', 'font-ui', 'font-mono', 'base-size', 'line-height', 'measure', 'sidebar-width', 'radius', 'chapter-number', 'dropcap-size', 'heading-transform', 'letter-spacing']
VAR_CONSTS = {'chapter-number': '0.78rem'}


def _theme_id(uid):
    return uid[len('book-'):] if uid.startswith('book-') else uid


THEMES = {}
for _g in GROUP_ORDER:
    for _uid, (_label, _group, _vals) in ALL_THEMES.items():
        if _group == _g:
            THEMES[_theme_id(_uid)] = (_label, _group, _vals)


def root_block(theme_id):
    label, group, vals = THEMES[theme_id]
    lines = [":root {", "  /* Theme: %s (%s). Change any value below. */" % (label, group)]
    for k in VAR_ORDER:
        lines.append("  --%s: %s;" % (k, VAR_CONSTS.get(k) or vals[k]))
    lines.append("}")
    return "\n".join(lines)


def theme_list():
    return [{"id": k, "label": v[0], "group": v[1], "block": root_block(k)} for k, v in THEMES.items()]


CSS_HEADER = """/*
  StoryGen stylesheet

  TOP:     global theme variables (colors, fonts, sizes). They apply to every page.
  MIDDLE:  base styles: header, chapter sidebar, library cards, prose.
  BOTTOM:  page specific rules. Every page has body classes, so a rule under one
           only affects those pages.

  Reading width is "measure". Paragraph style (indented like a printed book, or
  spaced like a web page) is chosen in Settings and sets body.prose-indented or
  body.prose-spaced.

  StoryGen never overwrites this file. "Apply theme" only replaces the :root block.
*/

/* ============ GLOBAL THEME (every page) ============ */
"""

BASE_CSS = """
/* ============ GLOBAL BASE STYLES (every page) ============ */
*, *::before, *::after { box-sizing: border-box; }
html { font-size: var(--base-size); -webkit-text-size-adjust: 100%; }
body { margin: 0; background: var(--bg); color: var(--text); font-family: var(--font-body); line-height: var(--line-height); }
a { color: var(--accent); text-underline-offset: 0.18em; }
a:focus-visible, summary:focus-visible { outline: 2px solid var(--accent); outline-offset: 2px; }
.skip { position: absolute; left: -9999px; }
.skip:focus { left: 1rem; top: 1rem; z-index: 20; padding: 0.5rem 0.75rem; background: var(--surface); color: var(--text); }
.ui { font-family: var(--font-ui); }

/* header */
.nav-toggle { position: absolute; opacity: 0; width: 1px; height: 1px; pointer-events: none; }
.site-header { background: var(--header-bg); color: var(--header-text); border-bottom: 1px solid var(--border); }
.site-header .wrap { display: flex; flex-wrap: wrap; align-items: baseline; gap: 0.3rem 1.5rem; padding: 0.9rem 1.25rem; max-width: 72rem; margin: 0 auto; }
.site-title { font-family: var(--font-heading); font-size: 1.35rem; font-weight: 700; color: var(--header-text); text-decoration: none; }
.tagline { color: var(--muted); font-size: 0.85rem; font-family: var(--font-ui); }
.site-nav { margin-left: auto; font-family: var(--font-ui); font-size: 0.9rem; }
.site-nav ul { display: flex; flex-wrap: wrap; gap: 0.25rem 1.1rem; list-style: none; margin: 0; padding: 0; }
.site-nav a { color: var(--header-text); text-decoration: none; border-bottom: 2px solid transparent; }
.site-nav a:hover { border-bottom-color: var(--border); }
.site-nav a[aria-current="page"] { color: var(--accent); border-bottom-color: var(--accent); }
.nav-button { display: none; font-family: var(--font-ui); font-size: 0.85rem; cursor: pointer; user-select: none; padding: 0.15rem 0.7rem; border: 1px solid var(--border); border-radius: var(--radius); }

/* layout */
.plain { max-width: 62rem; margin: 0 auto; padding: 2rem 1.25rem 4rem; }
.reading { display: grid; grid-template-columns: var(--sidebar-width) minmax(0, 1fr); align-items: start; min-height: calc(100vh - 3.6rem); }
.chapters-nav { min-height: calc(100vh - 3.6rem); }
.chapters-nav {
  position: sticky; top: 0; max-height: 100vh; overflow-y: auto; padding: 1.25rem 0.85rem 2rem;
  background: var(--sidebar-bg); color: var(--sidebar-text); border-right: 1px solid var(--border);
  font-family: var(--font-ui); font-size: 0.88rem;
}
.chapters-nav .in-story { display: block; font-family: var(--font-heading); font-size: 1.05rem; font-weight: 700; color: var(--sidebar-text); text-decoration: none; margin-bottom: 0.15rem; }
.chapters-nav .by { display: block; color: var(--muted); font-size: 0.8rem; margin-bottom: 0.9rem; }
.chapters-nav ol { list-style: none; margin: 0; padding: 0; counter-reset: ch; }
.chapters-nav li { counter-increment: ch; }
.chapters-nav li a { display: flex; gap: 0.5rem; padding: 0.3rem 0.55rem; border-radius: var(--radius); color: var(--sidebar-text); text-decoration: none; }
.chapters-nav li a::before { content: counter(ch); color: var(--muted); font-variant-numeric: tabular-nums; min-width: 1.3em; text-align: right; }
.chapters-nav li a:hover { background: var(--sidebar-active); }
.chapters-nav li a[aria-current="page"] { background: var(--sidebar-active); color: var(--accent); font-weight: 600; }
.chapters-nav .all-stories { display: block; margin-top: 1rem; padding-top: 0.75rem; border-top: 1px solid var(--border); color: var(--muted); font-size: 0.82rem; }
.reading main { min-width: 0; padding: 2.5rem clamp(1rem, 5vw, 3rem) 4rem; }
.sheet { max-width: var(--measure); margin: 0 auto; }

/* prose */
.prose { font-size: 1rem; }
.prose p { margin: 0 0 1.15rem; }
body.prose-indented .prose p + p { margin-top: -1.15rem; text-indent: 1.6em; }
body.prose-indented .prose p { margin-bottom: 1.15rem; }
body.prose-indented .prose blockquote p + p, body.prose-indented .prose li p + p { margin-top: 0; }
.prose em { font-style: italic; }
.prose h2, .prose h3 { font-family: var(--font-heading); line-height: 1.25; margin: 2.2rem 0 0.9rem; }
.prose h2 { font-size: 1.35rem; }
.prose h3 { font-size: 1.1rem; }
.prose blockquote { margin: 1.5rem 1.5rem; padding: 0; color: var(--muted); font-style: italic; }
.prose blockquote p + p { text-indent: 0; }
.prose hr { border: 0; margin: 2rem 0; text-align: center; }
.prose hr::after { content: "* * *"; letter-spacing: 0.6em; color: var(--muted); font-size: 0.9rem; }
.prose img { max-width: 100%; height: auto; border-radius: var(--radius); }
.prose code { font-family: var(--font-mono); font-size: 0.88em; background: var(--code-bg); padding: 0.1em 0.35em; border-radius: 3px; }
.prose pre { overflow-x: auto; padding: 0.9rem 1rem; background: var(--code-bg); border: 1px solid var(--border); border-radius: var(--radius); font-size: 0.85rem; line-height: 1.5; }
.prose pre code { background: none; padding: 0; }
.prose ul, .prose ol { margin: 0 0 1.15rem; padding-left: 1.4rem; }
.table-wrap { overflow-x: auto; }
.prose table { border-collapse: collapse; min-width: 100%; font-size: 0.92rem; }
.prose th, .prose td { border: 1px solid var(--border); padding: 0.35rem 0.6rem; text-align: left; }
.task-item { list-style: none; margin-left: -1.25rem; }
body.dropcap .prose.opening > p:first-of-type::first-letter {
  float: left; font-family: var(--font-heading); font-size: var(--dropcap-size); line-height: 0.82;
  padding: 0.08em 0.08em 0 0; color: var(--accent);
}
body.dropcap .prose.opening > p:first-of-type { text-indent: 0; }

/* chapter page */
.chapter-head { margin-bottom: 2.5rem; text-align: center; }
.chapter-head .in { display: block; font-family: var(--font-ui); font-size: var(--chapter-number); letter-spacing: 0.16em; text-transform: uppercase; color: var(--muted); }
.chapter-head .in a { color: inherit; text-decoration: none; }
.chapter-head h1 { font-family: var(--font-heading); font-size: 1.8rem; margin: 0.6rem 0 0.4rem; line-height: 1.2; }
.chapter-head .meta { font-family: var(--font-ui); font-size: 0.8rem; color: var(--muted); margin: 0; }
.note { margin: 2.5rem 0 0; padding: 1rem 1.15rem; background: var(--code-bg); border: 1px solid var(--border); border-radius: var(--radius); font-size: 0.92rem; }
.note h2 { font-family: var(--font-ui); font-size: 0.8rem; letter-spacing: 0.12em; text-transform: uppercase; color: var(--muted); margin: 0 0 0.5rem; }
.note p { margin: 0 0 0.6rem; text-indent: 0 !important; }
.note > :last-child { margin-bottom: 0; }
.the-end { margin: 3rem 0 0; text-align: center; font-family: var(--font-ui); font-size: 0.78rem; letter-spacing: 0.25em; text-transform: uppercase; color: var(--muted); }
.pager { display: flex; gap: 1rem; margin: 3rem 0 0; font-family: var(--font-ui); font-size: 0.9rem; }
.pager a { flex: 1 1 0; padding: 0.7rem 0.9rem; border: 1px solid var(--border); border-radius: var(--radius); text-decoration: none; color: var(--text); }
.pager a:hover { border-color: var(--accent); }
.pager .next { text-align: right; margin-left: auto; }
.pager small { display: block; color: var(--muted); font-size: 0.72rem; letter-spacing: 0.1em; text-transform: uppercase; }

/* story page and library */
.story-head { display: flex; flex-wrap: wrap; gap: 1.5rem; margin-bottom: 2rem; }
.story-head .cover { flex: 0 0 auto; width: 11rem; max-width: 40%; border: 1px solid var(--border); border-radius: var(--radius); }
.story-head .about { flex: 1 1 18rem; min-width: 0; }
.story-head h1 { font-family: var(--font-heading); font-size: 2rem; margin: 0 0 0.2rem; line-height: 1.15; }
.story-head .subtitle { font-family: var(--font-heading); font-style: italic; color: var(--muted); margin: 0 0 0.5rem; }
.byline { font-family: var(--font-ui); font-size: 0.9rem; color: var(--muted); margin: 0 0 0.75rem; }
.facts { display: flex; flex-wrap: wrap; gap: 0.4rem 0.75rem; list-style: none; margin: 0 0 1rem; padding: 0; font-family: var(--font-ui); font-size: 0.8rem; color: var(--muted); }
.tag { display: inline-block; padding: 0.05rem 0.6rem; border: 1px solid var(--border); border-radius: 99px; text-decoration: none; color: var(--muted); }
.tag:hover { color: var(--accent); border-color: var(--accent); }
.status { border-color: var(--accent); color: var(--accent); }
.blurb { margin: 0 0 1rem; }
.warnings { font-family: var(--font-ui); font-size: 0.85rem; color: var(--muted); margin: 0 0 1rem; }
.read-button { display: inline-block; padding: 0.55rem 1.4rem; background: var(--accent); color: var(--surface); border-radius: var(--radius); font-family: var(--font-ui); font-size: 0.92rem; text-decoration: none; }
.read-button:hover { opacity: 0.9; }
.toc { margin: 2.5rem 0 0; }
.toc h2 { font-family: var(--font-ui); font-size: 0.8rem; letter-spacing: 0.14em; text-transform: uppercase; color: var(--muted); margin: 0 0 0.75rem; }
.toc ol { list-style: none; margin: 0; padding: 0; counter-reset: ch; }
.toc li { counter-increment: ch; border-top: 1px solid var(--border); }
.toc li:last-child { border-bottom: 1px solid var(--border); }
.toc a { display: flex; align-items: baseline; gap: 0.75rem; padding: 0.65rem 0.25rem; text-decoration: none; color: var(--text); }
.toc a:hover { background: var(--sidebar-active); }
.toc a::before { content: counter(ch); color: var(--muted); font-variant-numeric: tabular-nums; min-width: 1.6em; text-align: right; font-family: var(--font-ui); font-size: 0.85rem; }
.toc .ch-title { flex: 1; }
.toc .ch-meta { font-family: var(--font-ui); font-size: 0.78rem; color: var(--muted); white-space: nowrap; }

.shelf { display: grid; grid-template-columns: repeat(auto-fill, minmax(17rem, 1fr)); gap: 1.75rem; margin: 2rem 0 0; }
.book { display: flex; gap: 1rem; }
.book > a { flex: 0 0 auto; text-decoration: none; }
.book .cover { flex: 0 0 auto; width: 7.5rem; border: 1px solid var(--border); border-radius: var(--radius); }
.book .cover.none { display: flex; align-items: center; justify-content: center; aspect-ratio: 2 / 3; background: var(--code-bg); color: var(--muted); font-family: var(--font-ui); font-size: 0.72rem; text-align: center; padding: 0.5rem; }
.book h2 { font-family: var(--font-heading); font-size: 1.15rem; margin: 0 0 0.15rem; line-height: 1.25; }
.book h2 a { color: var(--text); text-decoration: none; }
.book h2 a:hover { color: var(--accent); }
.book p { margin: 0 0 0.5rem; font-size: 0.92rem; }
.library-intro { max-width: var(--measure); }
.section-title { font-family: var(--font-ui); font-size: 0.8rem; letter-spacing: 0.14em; text-transform: uppercase; color: var(--muted); margin: 2.5rem 0 0; }
.page-body { max-width: var(--measure); }
.page-body h1 { font-family: var(--font-heading); font-size: 1.9rem; margin: 0 0 1.25rem; }
.updates { list-style: none; margin: 1rem 0 0; padding: 0; }
.updates li { padding: 0.55rem 0; border-top: 1px solid var(--border); font-size: 0.95rem; }
.updates .when { display: block; font-family: var(--font-ui); font-size: 0.78rem; color: var(--muted); }
.empty { color: var(--muted); }

.site-footer { border-top: 1px solid var(--border); color: var(--muted); font-family: var(--font-ui); font-size: 0.82rem; }
.site-footer .wrap { max-width: 72rem; margin: 0 auto; padding: 1.25rem; }
.site-footer p { margin: 0; }

@media (max-width: 820px) {
  .reading { display: block; }
  .nav-button { display: inline-block; }
  .site-nav { margin-left: 0; width: 100%; display: none; }
  .nav-toggle:checked ~ .site-header .site-nav { display: block; }
  .chapters-nav { position: static; max-height: none; border-right: 0; border-bottom: 1px solid var(--border); }
  .reading main { padding: 1.75rem 1.1rem 3rem; }
  .story-head .cover { width: 8rem; }
}
@media print {
  .chapters-nav, .site-nav, .pager, .nav-button, .site-header, .site-footer { display: none !important; }
  .reading { display: block; }
  .reading main { padding: 0; }
}
"""

PAGE_MARK = "/* ============ PAGE SPECIFIC RULES ============ */"
PAGE_HELP = """/*
  Library page:            body.page-library
  Extra pages:             body.page-your-page-slug
  Every story page:        body.page-story
  Every chapter page:      body.page-chapter
  One story and chapters:  body.story-your-story-slug
  Genre listings:          body.page-genre
  Example: body.story-the-lighthouse .prose { --measure: 30rem; }
*/
"""


def css_stub(label, cls):
    return "\n/* --- %s (body.%s) --- */\nbody.%s {\n}\n" % (label.replace("*/", ""), cls, cls)


def default_css(theme="paperback"):
    return (
        CSS_HEADER + root_block(theme) + "\n" + BASE_CSS + "\n" + PAGE_MARK + "\n" + PAGE_HELP
        + css_stub("Library page", "page-library") + css_stub("All chapters", "page-chapter")
    )



# ----------------------------------------------------------------------------
# Side menu collapse and dropdown menus
#
# Layouts with a menu down one side get a "Hide menu" button. It is a hidden checkbox and a
# label, so it works with JavaScript off: the CSS keys off html:has(#menu-collapse:checked).
# NAV_JS is a small inline script. It remembers the choice between pages (localStorage), and it
# closes dropdown menus (any <details data-drop>) when another one opens, when you click
# outside them, or when you press Escape. Without it the dropdowns still open and close, they
# just stay open until clicked again, and the menu shows again on every new page.
# ----------------------------------------------------------------------------

COLLAPSE_INPUT = '<input type="checkbox" id="menu-collapse" class="menu-collapse" aria-label="Hide the menu">'


def collapse_button(where="", hide="Hide menu", show="Show menu"):
    return ('<label for="menu-collapse" class="collapse-button%s"><span class="cb-hide">%s</span>'
            '<span class="cb-show">%s</span></label>' % (" " + where if where else "", hide, show))


NAV_JS = """<script>
(function () {
  var d = document, t = d.getElementById("menu-collapse"), key = "menu-collapsed";
  if (t) {
    try { if (localStorage.getItem(key) === "1") { t.checked = true; } } catch (e) {}
    t.addEventListener("change", function () {
      try { localStorage.setItem(key, t.checked ? "1" : "0"); } catch (e) {}
    });
  }
  function openDrops() { return d.querySelectorAll("details[data-drop][open]"); }
  d.addEventListener("toggle", function (e) {
    var el = e.target;
    if (!el.open || !el.hasAttribute || !el.hasAttribute("data-drop")) { return; }
    openDrops().forEach(function (o) { if (o !== el) { o.open = false; } });
  }, true);
  d.addEventListener("click", function (e) {
    openDrops().forEach(function (o) { if (!o.contains(e.target)) { o.open = false; } });
  });
  d.addEventListener("keydown", function (e) {
    if (e.key !== "Escape") { return; }
    openDrops().forEach(function (o) {
      var had = o.contains(d.activeElement), s = o.querySelector("summary");
      o.open = false;
      if (had && s) { s.focus(); }
    });
  });
})();
</script>"""

_COLLAPSED = "html:has(#menu-collapse:checked)"

COLLAPSE_BASE_CSS = """
/* Hide menu button: a checkbox and a label, no script needed */
.menu-collapse { position: absolute; opacity: 0; width: 1px; height: 1px; pointer-events: none; }
.collapse-button {
  display: none; align-items: center; gap: 0.5rem; width: max-content; cursor: pointer; user-select: none;
  padding: 0.25rem 0.7rem; font: 600 0.8rem/1.3 var(--font-ui, inherit); color: var(--muted);
  background: var(--surface); border: 1px solid var(--border); border-radius: var(--radius);
}
.collapse-button:hover { color: var(--accent); border-color: var(--accent); }
.collapse-button::before {
  content: ""; flex: none; width: 0.4em; height: 0.4em; margin-left: 0.15em;
  border-left: 2px solid currentColor; border-bottom: 2px solid currentColor; transform: rotate(45deg);
}
.collapse-button .cb-show { display: none; }
.in-main.collapse-button { margin: 0 0 1rem; }
html:has(#menu-collapse:focus-visible) .collapse-button { outline: 2px solid var(--accent); outline-offset: 2px; }
COLLAPSED .collapse-button::before { margin-left: 0; margin-right: 0.15em; transform: rotate(-135deg); }
COLLAPSED .collapse-button .cb-hide { display: none; }
COLLAPSED .collapse-button .cb-show { display: inline; }
/* Secure portal and Framed: the menu column hides at any width */
.collapse-button.always { display: inline-flex; }
COLLAPSED .pt-body { grid-template-columns: minmax(0, 1fr); }
COLLAPSED .pt-nav { display: none; }
@media print { .collapse-button { display: none !important; } }
""".replace("COLLAPSED", _COLLAPSED)


def page_scripts(side, html=""):
    """The very top of <body>: the Hide menu checkbox when the page has a side menu, then NAV_JS
    when there is a side menu or a dropdown (the Book layout's Contents) to look after."""
    out = COLLAPSE_INPUT + "\n" if side else ""
    if side or "data-drop" in html:
        out += NAV_JS + "\n"
    return out


STORY_COLLAPSE_CSS = COLLAPSE_BASE_CSS + """
/* StoryGen: on wide screens the chapter list beside a chapter can be hidden */
@media (min-width: 821px) {
  .reading .collapse-button { display: inline-flex; }
  COLLAPSED .reading { grid-template-columns: minmax(0, 1fr); }
  COLLAPSED .reading > .chapters-nav { display: none; }
}
COLLAPSED .pt-main .reading > .chapters-nav { display: block; }
""".replace("COLLAPSED", _COLLAPSED)


# ----------------------------------------------------------------------------
# Layouts
#
# A layout changes how the library is put together: whether chapters keep the sidebar, how the
# library page shows the stories (a shelf, a cover wall, a list with the latest chapters first,
# or one story in the spotlight) and how a story page opens. The theme in style.css still sets
# colors and fonts, so any theme works with any layout.
#
# The rules go to layout.css, which StoryGen rewrites on every build. Pages load it before
# style.css. Layout rules start with body.layout-NAME, which outranks the base styles in
# style.css, while a rule you write in style.css with the same weight still wins.
# ----------------------------------------------------------------------------

LAYOUT_SHARED_CSS = """
/* every layout: theme values the base styles in style.css do not use */
.site-title, .story-head h1, .chapter-head h1, .page-body h1, .book h2 { text-transform: var(--heading-transform, none); letter-spacing: var(--letter-spacing, 0); }
@media (max-width: 820px) {
  .reading .chapters-nav { min-height: 0; }
}
"""

LAYOUT_SOLO_CSS = """
/* chapters without the sidebar */
.solo { max-width: calc(var(--measure) + 6rem); margin: 0 auto; padding: 2.5rem 1.25rem 4rem; }
"""

LAYOUT_BOOK_CSS = LAYOUT_SOLO_CSS + """
/* Book: each chapter is a paper page, the chapter list is a Contents dropdown */
body.layout-book .site-header { background: none; border-bottom: 0; }
body.layout-book .site-header .wrap { justify-content: center; text-align: center; padding-top: 1.5rem; }
body.layout-book .site-title { font-size: 1rem; letter-spacing: 0.22em; text-transform: uppercase; }
body.layout-book .site-nav { margin-left: 0; width: 100%; }
body.layout-book .site-nav ul { justify-content: center; }
body.layout-book .solo .sheet, body.layout-book.page-library .plain, body.layout-book.page-genre .plain {
  background: var(--surface); border: 1px solid var(--border); border-radius: var(--radius);
  box-shadow: 0 1px 2px rgba(0, 0, 0, 0.06), 0 18px 40px -24px rgba(0, 0, 0, 0.35);
}
body.layout-book .solo .sheet { max-width: none; padding: clamp(1.5rem, 6vw, 4.5rem) clamp(1.25rem, 7vw, 5rem); }
body.layout-book.page-library .plain, body.layout-book.page-genre .plain { max-width: 48rem; margin: 2rem auto 4rem; padding: 2.5rem clamp(1.25rem, 5vw, 3.5rem); }
body.layout-book .contents-drop { margin: -0.5rem 0 2.5rem; text-align: center; font-family: var(--font-ui); font-size: 0.85rem; }
body.layout-book .contents-drop > summary { display: inline-block; cursor: pointer; padding: 0.3rem 1rem; border: 1px solid var(--border); border-radius: 99px; color: var(--muted); letter-spacing: 0.12em; text-transform: uppercase; font-size: 0.72rem; list-style: none; }
body.layout-book .contents-drop > summary::-webkit-details-marker { display: none; }
body.layout-book .contents-drop[open] > summary { color: var(--accent); border-color: var(--accent); }
body.layout-book .contents-drop .chapters-nav {
  position: static; min-height: 0; max-height: 55vh; margin: 0.75rem auto 0; max-width: 24rem; text-align: left;
  background: var(--bg); border: 1px solid var(--border); border-radius: var(--radius);
}
body.layout-book .chapter-head { margin-bottom: 3rem; }
body.layout-book .chapter-head h1 { font-size: 2.2rem; }
body.layout-book .chapter-head h1::after { content: ""; display: block; width: 3rem; height: 1px; margin: 1.25rem auto 0; background: var(--accent); }
body.layout-book .shelf { grid-template-columns: 1fr; gap: 0; }
body.layout-book .book { padding: 1.25rem 0; border-top: 1px solid var(--border); }
body.layout-book .book:first-child { border-top: 0; }
body.layout-book .book .cover { width: 5.5rem; }
body.layout-book .site-footer { border-top: 0; text-align: center; }
"""

LAYOUT_SHELF_CSS = """
/* Bookshelf: the library is a wall of covers; story pages open with a large cover */
body.layout-shelf .plain { max-width: 76rem; }
body.layout-shelf .shelf { grid-template-columns: repeat(auto-fill, minmax(10.5rem, 1fr)); gap: 2rem 1.5rem; }
body.layout-shelf .book { flex-direction: column; gap: 0.7rem; }
body.layout-shelf .book > a { display: block; }
body.layout-shelf .book .cover { display: block; width: 100%; aspect-ratio: 2 / 3; object-fit: cover; box-shadow: 0 14px 28px -14px rgba(0, 0, 0, 0.55); transition: transform 0.2s, box-shadow 0.2s; }
body.layout-shelf .book .cover.none { display: flex; font-family: var(--font-heading); font-size: 1rem; padding: 1rem; background: linear-gradient(160deg, color-mix(in srgb, var(--accent) 35%, var(--surface)), var(--code-bg)); color: var(--text); }
body.layout-shelf .book > a:hover .cover { transform: translateY(-4px); box-shadow: 0 20px 34px -14px rgba(0, 0, 0, 0.6); }
body.layout-shelf .book h2 { font-size: 1.02rem; }
body.layout-shelf .book .subtitle, body.layout-shelf .book p:not(.subtitle) { display: none; }
body.layout-shelf .book .facts { font-size: 0.72rem; margin: 0.3rem 0 0; }
body.layout-shelf .story-head { align-items: flex-end; gap: 2.25rem; }
body.layout-shelf .story-head .cover { width: 15rem; box-shadow: 0 20px 40px -18px rgba(0, 0, 0, 0.6); }
body.layout-shelf .story-head h1 { font-size: 2.5rem; }
body.layout-shelf.page-story .sheet { max-width: calc(var(--measure) + 10rem); }
body.layout-shelf .toc ol { display: grid; grid-template-columns: repeat(auto-fill, minmax(14rem, 1fr)); gap: 0.6rem; }
body.layout-shelf .toc li, body.layout-shelf .toc li:last-child { border: 1px solid var(--border); border-radius: var(--radius); }
body.layout-shelf .toc a { flex-wrap: wrap; height: 100%; padding: 0.7rem 0.85rem; }
body.layout-shelf .toc .ch-meta { flex-basis: 100%; padding-left: 2.35em; }
"""

LAYOUT_SERIAL_CSS = LAYOUT_SOLO_CSS + """
/* Serial: built for web serials. Latest chapters lead, chapters have navigation top and bottom */
body.layout-serial .site-header { background: color-mix(in srgb, var(--accent) 16%, var(--header-bg)); border-bottom: 3px solid var(--accent); }
body.layout-serial .site-nav a[aria-current="page"] { color: var(--accent); border-bottom-color: var(--accent); }
body.layout-serial .plain { max-width: 58rem; }
body.layout-serial .updates { margin: 0.75rem 0 0; border: 1px solid var(--border); border-radius: var(--radius); background: var(--surface); }
body.layout-serial .updates li { display: flex; flex-wrap: wrap; align-items: baseline; justify-content: space-between; gap: 0.25rem 1rem; padding: 0.7rem 1rem; }
body.layout-serial .updates li:first-child { border-top: 0; }
body.layout-serial .updates a { font-weight: 600; text-decoration: none; }
body.layout-serial .shelf { grid-template-columns: 1fr; gap: 0; margin-top: 0.75rem; border: 1px solid var(--border); border-radius: var(--radius); background: var(--surface); }
body.layout-serial .book { align-items: center; padding: 0.85rem 1rem; border-top: 1px solid var(--border); }
body.layout-serial .book:first-child { border-top: 0; }
body.layout-serial .book .cover { width: 3.4rem; }
body.layout-serial .book .cover.none { font-size: 0.55rem; padding: 0.25rem; }
body.layout-serial .book .facts { margin: 0; }
body.layout-serial .book p:not(.subtitle) { margin-bottom: 0.3rem; }
body.layout-serial .solo { max-width: calc(var(--measure) + 4rem); }
body.layout-serial .pager { margin: 2.5rem 0 0; }
body.layout-serial .pager.top { margin: 0 0 2.5rem; }
body.layout-serial .pager a { text-align: center; }
body.layout-serial .pager .index { flex: 0 0 auto; }
body.layout-serial .pager .prev { text-align: left; }
body.layout-serial .pager .next { text-align: right; }
body.layout-serial .chapter-head { text-align: left; padding-bottom: 1.25rem; border-bottom: 1px solid var(--border); }
body.layout-serial .toc li a { padding: 0.5rem 0.25rem; }
@media (max-width: 600px) {
  body.layout-serial .pager a { padding: 0.6rem 0.5rem; font-size: 0; }
  body.layout-serial .pager small { margin: 0; font-size: 0.75rem; }
}
"""

LAYOUT_SPOTLIGHT_CSS = """
/* Spotlight: the first story fills the top of the library; story pages open on a cover backdrop */
body.layout-spotlight .plain { max-width: 72rem; }
body.layout-spotlight .shelf { grid-template-columns: repeat(auto-fill, minmax(18rem, 1fr)); }
body.layout-spotlight .book { padding: 1rem; background: var(--surface); border: 1px solid var(--border); border-radius: var(--radius); }
body.layout-spotlight .book.featured {
  grid-column: 1 / -1; gap: clamp(1rem, 4vw, 2.5rem); padding: clamp(1.25rem, 4vw, 2.5rem); align-items: center;
  background: linear-gradient(135deg, color-mix(in srgb, var(--accent) 20%, var(--surface)) 0%, var(--surface) 70%);
}
body.layout-spotlight .book.featured .cover { width: clamp(8rem, 22vw, 14rem); box-shadow: 0 20px 40px -18px rgba(0, 0, 0, 0.6); }
body.layout-spotlight .book.featured h2 { font-size: clamp(1.6rem, 4vw, 2.4rem); }
body.layout-spotlight .book.featured p { font-size: 1.02rem; }
body.layout-spotlight .book .read-button { margin-top: 0.5rem; }
body.layout-spotlight .story-backdrop {
  position: relative; height: 15rem; overflow: hidden; border-bottom: 1px solid var(--border);
  background: linear-gradient(160deg, color-mix(in srgb, var(--accent) 40%, var(--bg)), var(--bg));
}
body.layout-spotlight .story-backdrop img { position: absolute; inset: -40px; width: calc(100% + 80px); height: calc(100% + 80px); object-fit: cover; filter: blur(24px) saturate(1.2); opacity: 0.6; }
body.layout-spotlight.page-story .reading main, body.layout-spotlight.page-story .plain { padding-top: 0; }
body.layout-spotlight.page-story .story-head { position: relative; margin-top: -6rem; }
body.layout-spotlight.page-story .story-head .cover { width: 12rem; box-shadow: 0 22px 44px -18px rgba(0, 0, 0, 0.65); }
@media (min-width: 700px) {
  body.layout-spotlight.page-story .story-head .about { padding-top: 6.5rem; }
}
body.layout-spotlight.page-story .story-head.no-cover { margin-top: -4rem; }
body.layout-spotlight.page-story .story-head.no-cover .about { padding-top: 0; }
body.layout-spotlight.page-story .story-head.no-cover h1 { font-size: 2.6rem; }
"""

# ----------------------------------------------------------------------------
# Secure portal layout
#
# A late-90s "secure system" site: classification banners above and below, a stack of warning
# lines, a framed page with a chrome title, a flag and a seal, the menu in a column on the left,
# and a webring, hit counter and 88x31 badges at the bottom. What it shows is set in Settings
# under "Secure portal layout": the text, the line breaks in the warning box, which pieces appear and
# the layout's own colors. The theme still sets the page, panel, text, link and font colors.
# "Secure portal" in the Retro group is the palette it was made with, but any theme works.
# ----------------------------------------------------------------------------

PORTAL_COLORS = (
    ("banner_bg", "#7a0e0e", "Banner background"),
    ("banner_line", "#ff2a2a", "Banner edges"),
    ("banner_text", "#ffffff", "Banner text"),
    ("warn_text", "#ff2a2a", "Warning text"),
    ("heading", "#ff2a2a", "Headings and bullets"),
    ("highlight", "#ffcc00", "Highlights"),
    ("visited", "#9966cc", "Visited links"),
    ("term", "#b8d8c0", "Code text"),
    ("frame", "#555555", "Frame lines"),
)
PORTAL_TEXT = (("banner", 200), ("warning", 2000), ("seal_text", 120), ("seal_caption", 60), ("nav_title", 60),
               ("nav_note", 300), ("construction", 200), ("webring", 120), ("counter_label", 80), ("counter", 12),
               ("counter_note", 120), ("badges", 600))
PORTAL_BOOLS = ("banner_bottom", "warning_big", "blink", "chrome", "flag", "seal")
PORTAL_DEFAULTS = {
    "banner": "TOP SECRET // SCI // NOFORN // ORCON",
    "banner_bottom": True,
    "warning": ("*** WARNING ***\n"
                "*** UNAUTHORIZED ACCESS TO THIS SYSTEM IS A FEDERAL OFFENSE ***\n"
                "*** THIS SESSION IS BEING MONITORED, RECORDED, AND NARRATED ***\n"
                "*** A SATELLITE HAS BEEN REPOSITIONED OVER YOUR GENERAL AREA ***\n"
                "*** DO NOT UNPLUG YOUR MODEM ***"),
    "warning_big": True,
    "blink": True,
    "chrome": True,
    "flag": True,
    "seal": True,
    "seal_text": "",
    "seal_caption": "NOT A REAL SEAL",
    "nav_title": "NAVIGATION",
    "nav_note": "This site is best viewed with Netscape Navigator 4.0 at 800x600 in 256 colors.",
    "construction": "THIS SECTION UNDER CONSTRUCTION SINCE 1998",
    "webring": "The Secret Government Webring",
    "counter_label": "You are visitor number",
    "counter": "0000007",
    "counter_note": "since 04/12/98",
    "badges": "Y2K COMPLIANT\nBEST VIEWED AT 800x600\nMADE WITH NOTEPAD.EXE\nSIGN OUR GUESTBOOK",
    "width": 860,
}
PORTAL_DEFAULTS.update({k: v for k, v, _ in PORTAL_COLORS})
_PORTAL_HEX = re.compile(r"^#(?:[0-9a-fA-F]{3}|[0-9a-fA-F]{6})$")
_PORTAL_SMALL = {"a", "an", "and", "at", "by", "for", "in", "of", "on", "or", "the", "to"}


def clean_portal(d, current=None):
    """Secure portal settings with every value checked: text trimmed to length, colors as #hex only."""
    out = dict(PORTAL_DEFAULTS)
    if isinstance(current, dict):
        out.update({k: v for k, v in current.items() if k in PORTAL_DEFAULTS})
    if isinstance(d, dict):
        out.update({k: v for k, v in d.items() if k in PORTAL_DEFAULTS})
    for k, limit in PORTAL_TEXT:
        out[k] = str(out[k] if out[k] is not None else "").replace("\r\n", "\n").replace("\r", "\n")[:limit]
    for k in PORTAL_BOOLS:
        out[k] = bool(out[k])
    for k, default, _ in PORTAL_COLORS:
        v = str(out[k] or "").strip()
        out[k] = v.lower() if _PORTAL_HEX.match(v) else default
    try:
        out["width"] = max(640, min(1600, int(out["width"])))
    except (TypeError, ValueError):
        out["width"] = PORTAL_DEFAULTS["width"]
    return out


def portal_vars_css(p):
    lines = ["body.layout-secure {", "  --pt-width: %dpx;" % p["width"]]
    lines += ["  --pt-%s: %s;" % (k.replace("_", "-"), p[k]) for k, _, _ in PORTAL_COLORS]
    return "\n/* Portal width and colors, from Settings > Secure portal layout */\n" + "\n".join(lines) + "\n}\n"


def _portal_lines(text):
    return [ln.strip() for ln in str(text or "").split("\n") if ln.strip()]


def portal_seal(p, title):
    lines = _portal_lines(p["seal_text"])[:3]
    if not lines:
        words = [w for w in re.findall(r"[A-Za-z0-9]+", title or "") if w.lower() not in _PORTAL_SMALL]
        initials = ".".join(w[0] for w in words[:5]).upper()
        lines = ["SEAL OF", "★", (initials + ".") if initials else "THIS SITE"]
    parts = []
    for ln in lines:
        parts.append(("<b>%s</b>" if len(ln) <= 2 else "<span>%s</span>") % esc(ln))
    cap = '<div class="pt-seal-cap">%s</div>' % esc(p["seal_caption"]) if p["seal_caption"].strip() else ""
    return ('<div class="pt-seal-box"><div class="pt-seal" aria-hidden="true"><div>%s</div></div>%s</div>'
            % ("".join(parts), cap))


def portal_body(p, *, title, brand, nav, main, footer):
    """The body of a Secure portal page. brand: the title link and tagline. nav: the menu (or a wiki
    sidebar), shown in the left column. main and footer: what the page would show anyway."""
    out = []
    banner = p["banner"].strip()
    if banner:
        out.append('<div class="pt-banner">%s</div>' % esc(banner))
    lines = _portal_lines(p["warning"])
    if lines:
        cls = "pt-warn" + (" big" if p["warning_big"] else "") + (" blink" if p["blink"] else "")
        out.append('<div class="%s" role="note">\n%s\n</div>' % (cls, "\n".join("<p>%s</p>" % esc(ln) for ln in lines)))
    head = []
    if p["flag"]:
        head.append('<div class="pt-flagpole" aria-hidden="true"><div class="pt-flag"></div></div>')
    head.append('<div class="pt-brand%s">%s</div>' % (" chrome" if p["chrome"] else "", brand))
    if p["seal"]:
        head.append(portal_seal(p, title))
    out.append('<div class="pt-frame">\n<header class="pt-head%s">\n%s\n</header>'
               % ("" if p["flag"] or p["seal"] else " solo", "\n".join(head)))
    side = ""
    if nav.strip():
        t = '<div class="pt-nav-title">%s</div>\n' % esc(p["nav_title"]) if p["nav_title"].strip() else ""
        note = '\n<p class="pt-note">%s</p>' % esc(p["nav_note"]) if p["nav_note"].strip() else ""
        side = '<aside class="pt-nav">\n%s%s%s\n</aside>\n' % (t, nav, note)
    cons = ('\n<div class="pt-construction"><p>%s</p></div>' % esc(p["construction"])
            if p["construction"].strip() else "")
    out.append('<div class="pt-body%s">\n%s<div class="pt-main">\n%s%s\n</div>\n</div>'
               % ("" if side else " no-nav", side, main, cons))
    foot = []
    if p["webring"].strip():
        foot.append('<div class="pt-ring"><strong>%s</strong><a href="#">&lt;&lt; Prev</a> | <a href="#">Random</a> | '
                    '<a href="#">List Sites</a> | <a href="#">Next &gt;&gt;</a></div>' % esc(p["webring"]))
    digits = re.sub(r"\s+", "", p["counter"])
    if digits:
        foot.append('<p class="pt-counter">%s <span class="pt-digits">%s</span> %s</p>'
                    % (esc(p["counter_label"]), "".join("<span>%s</span>" % esc(ch) for ch in digits),
                       esc(p["counter_note"])))
    badges = _portal_lines(p["badges"])[:12]
    if badges:
        foot.append('<div class="pt-badges">%s</div>'
                    % "".join('<span class="pt-badge b%d">%s</span>' % (i % 5 + 1, esc(b)) for i, b in enumerate(badges)))
    if foot or footer.strip():
        out.append('<div class="pt-foot">\n%s%s\n</div>' % ("\n".join(foot), footer))
    out.append("</div>")
    if banner and p["banner_bottom"]:
        out.append('<div class="pt-banner bottom">%s</div>' % esc(banner))
    return "\n".join(out)


PORTAL_CSS = """
/* Site layout, Secure portal: a late-90s secure system page. Colors under --pt-* come from Settings. */
body.layout-secure { padding-bottom: 1.25rem; }
body.layout-secure a:visited { color: var(--pt-visited); }
body.layout-secure .pt-banner {
  background: var(--pt-banner-bg); color: var(--pt-banner-text); text-align: center;
  font: 700 0.8125rem/1.4 var(--font-heading); letter-spacing: 0.2em; padding: 0.3rem 0.6rem;
  border-top: 1px solid var(--pt-banner-line); border-bottom: 1px solid var(--pt-banner-line);
}
body.layout-secure .pt-banner.bottom { margin-top: 1.25rem; }
body.layout-secure .pt-warn, body.layout-secure .pt-frame { width: min(var(--pt-width), calc(100% - 2rem)); margin: 1.25rem auto 0; }
body.layout-secure .pt-warn {
  padding: 0.65rem 0.9rem; background: var(--code-bg); color: var(--pt-warn-text); text-align: center;
  font: 700 0.875rem/1.6 var(--font-mono); border: 2px ridge var(--pt-frame); border-bottom: 0;
}
body.layout-secure .pt-warn p { margin: 0; }
body.layout-secure .pt-warn.big p:first-child { font-size: 1.15em; margin-bottom: 0.25rem; }
body.layout-secure .pt-warn.big.blink p:first-child { animation: pt-blink 1.2s steps(1) infinite; }
body.layout-secure .pt-warn + .pt-frame { margin-top: 0; }
body.layout-secure .pt-frame { border: 2px ridge var(--pt-frame); background: var(--surface); color: var(--text); }
body.layout-secure .pt-head {
  display: grid; grid-template-columns: auto minmax(0, 1fr) auto; align-items: center; gap: 1rem;
  padding: 0.9rem 1rem; background: var(--header-bg); color: var(--header-text); border-bottom: 2px ridge var(--pt-frame);
}
body.layout-secure .pt-head.solo { grid-template-columns: minmax(0, 1fr); }
body.layout-secure .pt-brand { grid-column: 2; text-align: center; min-width: 0; }
body.layout-secure .pt-head.solo .pt-brand { grid-column: 1; }
body.layout-secure .pt-brand .site-title {
  display: inline-block; font: 900 clamp(1.4rem, 3.6vw, 2rem)/1.08 "Arial Black", Impact, var(--font-heading);
  letter-spacing: 0.02em; color: var(--header-text); text-decoration: none; overflow-wrap: anywhere;
}
body.layout-secure .pt-brand.chrome .site-title {
  background: linear-gradient(#ffffff 0%, #bdbdbd 44%, #3a3a3a 50%, #9a9a9a 62%, #ffffff 100%);
  -webkit-background-clip: text; background-clip: text; color: transparent;
  filter: drop-shadow(2px 2px 0 var(--pt-banner-bg));
}
body.layout-secure .pt-brand .tagline { display: block; margin: 0.45rem 0 0; font-style: italic; color: var(--muted); }
body.layout-secure .pt-flagpole { grid-column: 1; display: flex; align-items: flex-start; }
body.layout-secure .pt-flagpole::before { content: ""; width: 4px; height: 92px; margin-right: 2px; background: linear-gradient(90deg, #444, #bbb, #444); }
body.layout-secure .pt-flag {
  position: relative; width: 104px; height: 56px; border: 1px solid #222;
  background: repeating-linear-gradient(to bottom, #a01a1a 0 7.6923%, #d8d8d8 7.6923% 15.3846%);
  transform-origin: left center; animation: pt-wave 1.6s ease-in-out infinite alternate;
}
body.layout-secure .pt-flag::before {
  content: ""; position: absolute; left: 0; top: 0; width: 40%; height: 53.85%; background-color: #2a2a5e;
  background-image: radial-gradient(#ddd 0.9px, transparent 1.3px); background-size: 6.9px 6px; background-position: 1px 1px;
}
body.layout-secure .pt-seal-box { grid-column: 3; }
body.layout-secure .pt-seal {
  position: relative; width: max(92px, 11.5em); height: max(92px, 11.5em); margin: 0 auto; border-radius: 50%; border: 2px solid #8a7420;
  background: radial-gradient(circle, #141a33 0 44%, #8a7420 45% 48%, #141a33 49% 68%, #8a7420 69% 72%, #0a0a0a 73%);
  display: flex; align-items: center; justify-content: center; text-align: center;
  color: #c9a227; font: 700 8px/1.15 Arial, Helvetica, sans-serif; letter-spacing: 0.06em;
}
body.layout-secure .pt-seal::before { content: ""; position: absolute; inset: 7px; border-radius: 50%; border: 1px dashed #8a7420; animation: pt-spin 14s linear infinite; }
body.layout-secure .pt-seal span, body.layout-secure .pt-seal b { display: block; max-width: 6.75em; overflow-wrap: anywhere; }
body.layout-secure .pt-seal b { font-size: 18px; line-height: 1; margin: 1px auto; }
body.layout-secure .pt-seal-cap { margin-top: 0.3rem; font: 700 9px Arial, Helvetica, sans-serif; color: var(--muted); text-align: center; }
body.layout-secure .pt-body { display: grid; grid-template-columns: 11rem minmax(0, 1fr); align-items: stretch; }
body.layout-secure .pt-body.no-nav { grid-template-columns: minmax(0, 1fr); }
body.layout-secure .pt-nav {
  min-width: 0; padding: 0.9rem 0.75rem; background: var(--sidebar-bg); color: var(--sidebar-text);
  border-right: 2px ridge var(--pt-frame); font: 0.8125rem/1.45 var(--font-ui);
}
body.layout-secure .pt-nav-title {
  margin: 0 0 0.55rem; padding-bottom: 0.2rem; border-bottom: 1px solid var(--pt-frame);
  color: var(--pt-highlight); font: 700 0.75rem/1.3 var(--font-ui); letter-spacing: 0.04em;
}
body.layout-secure .pt-nav .site-nav { display: block; width: auto; margin: 0; font: inherit; }
body.layout-secure .pt-nav .site-nav ul { display: block; margin: 0; padding: 0; list-style: none; }
body.layout-secure .pt-nav .site-nav li { position: relative; margin: 0 0 0.35rem; padding-left: 0.8rem; }
body.layout-secure .pt-nav .site-nav li::before { content: ""; position: absolute; left: 0; top: 0.45em; width: 0.4rem; height: 0.4rem; background: var(--pt-heading); }
body.layout-secure .pt-nav .site-nav a { display: inline; padding: 0; border: 0; border-radius: 0; background: none; color: var(--accent); text-decoration: underline; }
body.layout-secure .pt-nav .site-nav a:visited { color: var(--pt-visited); }
body.layout-secure .pt-nav .site-nav a:hover { color: var(--pt-highlight); background: none; }
body.layout-secure .pt-nav .site-nav a[aria-current="page"], body.layout-secure .pt-nav .site-nav a.active { color: var(--pt-highlight); font-weight: 700; }
body.layout-secure .pt-note { margin: 1.1rem 0 0; font-size: 0.6875rem; color: var(--muted); }
body.layout-secure .pt-main { min-width: 0; padding: 1.1rem 1.35rem 1.35rem; }
body.layout-secure .pt-main h1, body.layout-secure .pt-main h2, body.layout-secure .pt-main h3 { color: var(--pt-heading); font-family: var(--font-heading); }
body.layout-secure .pt-main h1 a, body.layout-secure .pt-main h2 a, body.layout-secure .pt-main h3 a { color: inherit; }
body.layout-secure .pt-main hr { height: 0; border: 0; border-top: 1px solid var(--pt-frame); border-bottom: 1px solid var(--code-bg); background: none; margin: 1.25rem 0; }
body.layout-secure .pt-main pre { background: var(--code-bg); color: var(--pt-term); border: 1px solid var(--pt-frame); border-radius: 0; }
body.layout-secure .pt-main code { color: var(--pt-term); }
body.layout-secure .pt-main blockquote {
  margin: 1rem 0; padding: 0.5rem 0.8rem; border: 1px dashed var(--pt-highlight); border-radius: 0;
  background: none; color: var(--text); font-style: normal;
}
body.layout-secure .pt-main blockquote strong { color: var(--pt-highlight); }
body.layout-secure .pt-main table { border-collapse: collapse; border: 1px solid var(--pt-frame); }
body.layout-secure .pt-main th, body.layout-secure .pt-main td { border: 1px solid var(--pt-frame); }
body.layout-secure .pt-main th { background: var(--header-bg); color: var(--header-text); }
body.layout-secure .pt-construction { margin-top: 1.5rem; padding: 5px; background: repeating-linear-gradient(45deg, #000 0 14px, var(--pt-highlight) 14px 28px); }
body.layout-secure .pt-construction p { margin: 0; padding: 0.4rem; background: #000; color: var(--pt-highlight); text-align: center; font: 700 0.875rem/1.4 var(--font-heading); }
body.layout-secure .pt-foot {
  padding: 1rem; border-top: 2px ridge var(--pt-frame); background: var(--header-bg); color: var(--muted);
  text-align: center; font: 0.75rem/1.5 var(--font-ui);
}
body.layout-secure .pt-ring { display: inline-block; padding: 0.4rem 0.75rem; border: 2px outset var(--pt-frame); background: var(--code-bg); }
body.layout-secure .pt-ring strong { display: block; margin-bottom: 0.15rem; color: var(--pt-highlight); }
body.layout-secure .pt-counter { margin: 0.85rem 0 0; }
body.layout-secure .pt-digits span {
  display: inline-block; margin: 0 1px; padding: 0 3px; background: #000; color: var(--pt-heading);
  border: 1px solid var(--pt-frame); font: 700 1rem/1.3 var(--font-mono);
}
body.layout-secure .pt-badges { display: flex; flex-wrap: wrap; justify-content: center; gap: 6px; margin-top: 0.85rem; }
body.layout-secure .pt-badge {
  display: flex; align-items: center; justify-content: center; width: max(88px, 9.8em); min-height: 31px; padding: 2px;
  border: 1px solid var(--pt-frame); text-align: center; font: 700 9px/1.1 Arial, Helvetica, sans-serif; overflow: hidden;
}
body.layout-secure .pt-badge.b1 { background: linear-gradient(#001, #004); color: var(--pt-highlight); }
body.layout-secure .pt-badge.b2 { background: #000; color: var(--pt-term); font-family: "Courier New", Courier, monospace; }
body.layout-secure .pt-badge.b3 { background: linear-gradient(#333, #111); color: #ddd; }
body.layout-secure .pt-badge.b4 { background: linear-gradient(#300, #800); color: #fff; }
body.layout-secure .pt-badge.b5 { background: var(--pt-highlight); color: #000; }
body.layout-secure .pt-foot .site-footer { margin: 0.85rem 0 0; padding: 0; border: 0; background: none; color: var(--muted); }
body.layout-secure .pt-foot .site-footer > * { max-width: none; margin: 0; padding: 0; }
body.layout-secure .pt-foot .site-footer p { margin: 0; }
@keyframes pt-blink { 50% { visibility: hidden; } }
@keyframes pt-wave { from { transform: skewY(-3deg) scaleX(0.97); } to { transform: skewY(3deg) scaleX(1); } }
@keyframes pt-spin { to { transform: rotate(360deg); } }
@media (max-width: 720px) {
  body.layout-secure .pt-head { grid-template-columns: minmax(0, 1fr); }
  body.layout-secure .pt-brand { grid-column: 1; }
  body.layout-secure .pt-flagpole, body.layout-secure .pt-seal-box { display: none; }
  body.layout-secure .pt-body { display: block; }
  body.layout-secure .pt-nav { border-right: 0; border-bottom: 2px ridge var(--pt-frame); }
  body.layout-secure .pt-main { padding: 0.9rem; }
}
@media (prefers-reduced-motion: reduce) {
  body.layout-secure .pt-warn p, body.layout-secure .pt-flag, body.layout-secure .pt-seal::before { animation: none !important; }
}
@media print {
  body.layout-secure .pt-banner, body.layout-secure .pt-warn, body.layout-secure .pt-nav, body.layout-secure .pt-foot { display: none; }
  body.layout-secure .pt-frame { border: 0; width: auto; }
}
"""

PORTAL_DESC = ("A 1998 secure-system site: classification banners, a box of warning lines, a framed page with a chrome "
               "title, flag and seal, the menu in a column on the left and a webring, hit counter and badges at the "
               "bottom. Set its text, line breaks and colors in Settings under Secure portal layout. Pairs with the "
               "Secure portal theme.")

# ----------------------------------------------------------------------------
# Framed layout
#
# The Secure portal's page structure with none of its costume: an optional bar across the top,
# an optional notice box, then one framed page with the title row on top (an image either side
# if you want), the menu in a column on the left, the content on the right and the footer
# along the bottom. Colors and fonts all come from the theme, so it reads as an ordinary site.
# Its text and images are set in Settings under "Framed layout".
# ----------------------------------------------------------------------------

FRAME_TEXT = (("top_bar", 200), ("notice", 2000), ("left_image", 400), ("right_image", 400), ("nav_title", 60),
              ("nav_note", 300))
FRAME_DEFAULTS = {
    "top_bar": "",
    "bottom_bar": False,
    "notice": "",
    "left_image": "",
    "right_image": "",
    "nav_title": "Menu",
    "nav_note": "",
    "width": 960,
}


def clean_frame(d, current=None):
    """Framed layout settings with every value checked."""
    out = dict(FRAME_DEFAULTS)
    if isinstance(current, dict):
        out.update({k: v for k, v in current.items() if k in FRAME_DEFAULTS})
    if isinstance(d, dict):
        out.update({k: v for k, v in d.items() if k in FRAME_DEFAULTS})
    for k, limit in FRAME_TEXT:
        out[k] = str(out[k] if out[k] is not None else "").replace("\r\n", "\n").replace("\r", "\n")[:limit]
    for k in ("left_image", "right_image"):
        out[k] = out[k].strip()
    out["bottom_bar"] = bool(out["bottom_bar"])
    try:
        out["width"] = max(640, min(1600, int(out["width"])))
    except (TypeError, ValueError):
        out["width"] = FRAME_DEFAULTS["width"]
    return out


def frame_vars_css(f):
    return "\n/* Framed width, from Settings > Framed layout */\nbody.layout-frame { --pt-width: %dpx; }\n" % f["width"]


def _frame_src(url, prefix):
    """An image path from the settings as a src: a full web address as is, a site path made
    relative to the page, anything else (other schemes) dropped."""
    url = str(url or "").strip()
    if not url:
        return ""
    if re.match(r"^https?://", url, re.I):
        return url
    if url.startswith("//") or re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", url):
        return ""
    return prefix + url.lstrip("/")


def frame_body(f, *, prefix, title, brand, nav, main, footer):
    """The body of a Framed page. Same arguments as portal_body, plus prefix for image paths."""
    out = []
    bar = f["top_bar"].strip()
    if bar:
        out.append('<div class="pt-banner">%s</div>' % esc(bar))
    lines = _portal_lines(f["notice"])
    if lines:
        out.append('<div class="pt-warn" role="note">\n%s\n</div>' % "\n".join("<p>%s</p>" % esc(ln) for ln in lines))
    head = []
    left, right = _frame_src(f["left_image"], prefix), _frame_src(f["right_image"], prefix)
    if left:
        head.append('<div class="pt-img left"><img src="%s" alt=""></div>' % attr(left))
    head.append('<div class="pt-brand">%s</div>' % brand)
    if right:
        head.append('<div class="pt-img right"><img src="%s" alt=""></div>' % attr(right))
    out.append('<div class="pt-frame">\n<header class="pt-head%s">\n%s\n</header>'
               % ("" if left or right else " solo", "\n".join(head)))
    side = ""
    if nav.strip():
        t = '<div class="pt-nav-title">%s</div>\n' % esc(f["nav_title"]) if f["nav_title"].strip() else ""
        note = '\n<p class="pt-note">%s</p>' % esc(f["nav_note"]) if f["nav_note"].strip() else ""
        side = '<aside class="pt-nav">\n%s%s%s\n</aside>\n' % (t, nav, note)
    out.append('<div class="pt-body%s">\n%s<div class="pt-main">\n%s\n</div>\n</div>'
               % ("" if side else " no-nav", side, main))
    if footer.strip():
        out.append('<div class="pt-foot">\n%s\n</div>' % footer)
    out.append("</div>")
    if bar and f["bottom_bar"]:
        out.append('<div class="pt-banner bottom">%s</div>' % esc(bar))
    return "\n".join(out)


# ----------------------------------------------------------------------------
# Logo and fonts (Settings > Logo and fonts)
#
# The logo is any image in assets/ or a full URL. It can sit left or right of the site title,
# above it, in place of it, or as a banner across the top of the header, and it can repeat in the
# footer and serve as the browser tab icon.
#
# Uploaded fonts go to assets/fonts/ and get @font-face rules in layout.css. Each one can be
# picked for body text, headings, menus and small text, or code. The picks override the theme's
# --font-* variables with an html:root rule, which outranks the :root block in style.css, so
# changing the theme keeps your fonts. A font-family rule you write yourself in style.css still
# wins, since it targets elements directly.
# ----------------------------------------------------------------------------

FONT_EXT = {".woff2": "woff2", ".woff": "woff", ".ttf": "truetype", ".otf": "opentype"}
FONT_MAGIC = {".woff2": (b"wOF2",), ".woff": (b"wOFF",), ".ttf": (b"\x00\x01\x00\x00", b"true", b"ttcf"),
              ".otf": (b"OTTO", b"\x00\x01\x00\x00")}
MAX_FONT = 10 * 1024 * 1024
FONT_PATH = re.compile(r"^assets/fonts/[A-Za-z0-9_.-]+\.(?:woff2|woff|ttf|otf)$")
FONT_WEIGHTS = ("100", "200", "300", "400", "500", "600", "700", "800", "900", "100 900")
LOGO_PLACES = ("left", "right", "above", "replace", "banner", "none")
FONT_ROLES = (("font_body", "font-body", "system-ui, sans-serif"),
              ("font_heading", "font-heading", "system-ui, sans-serif"),
              ("font_ui", "font-ui", "system-ui, sans-serif"),
              ("font_mono", "font-mono", "ui-monospace, monospace"))
BRAND_DEFAULTS = {"logo": "", "logo_alt": "", "logo_place": "left", "logo_height": 48, "logo_footer": False,
                  "footer_height": 32, "favicon": False, "fonts": [], "font_body": "", "font_heading": "",
                  "font_ui": "", "font_mono": ""}
_WEIGHT_WORDS = (("extralight", "200"), ("ultralight", "200"), ("semibold", "600"), ("demibold", "600"),
                 ("extrabold", "800"), ("ultrabold", "800"), ("hairline", "100"), ("thin", "100"),
                 ("light", "300"), ("regular", "400"), ("book", "400"), ("normal", "400"), ("medium", "500"),
                 ("bold", "700"), ("heavy", "900"), ("black", "900"))
LOGO_CSS = """
.site-title.has-logo { display: inline-flex; align-items: center; gap: 0.6rem; }
.site-logo { display: block; height: var(--logo-height); width: auto; max-width: 100%; }
.site-title.logo-replace .site-logo { max-width: min(100%, 80vw); object-fit: contain; }
.site-title.logo-above { display: inline-block; text-align: center; }
.site-title.logo-above .site-logo { display: inline-block; vertical-align: top; }
html body .site-header .wrap { align-items: last baseline; }
.site-title.logo-above .site-title-text { display: block; margin-top: 0.35rem; }
html body a.site-title.has-logo.has-logo.has-logo { display: inline-flex; }
html body a.site-title.logo-above.logo-above.logo-above { display: inline-block; }
.site-banner { line-height: 0; text-align: center; padding: 0.5rem 0 0; }
.site-banner a { display: inline-block; max-width: 100%; }
.site-banner img { display: inline-block; max-width: 100%; height: auto; max-height: var(--logo-height); }
.footer-logo-link { display: inline-block; line-height: 0; margin: 0 0 0.5rem; }
.footer-logo { display: inline-block; height: var(--logo-footer-height); width: auto; max-width: 100%; }
@media (max-width: 640px) { .site-logo { max-height: min(var(--logo-height), 56px); } }
"""


def _clamp_int(v, lo, hi, default):
    try:
        return max(lo, min(hi, int(v)))
    except (TypeError, ValueError):
        return default


def clean_family(s):
    """A font family name that is safe inside CSS quotes: letters, digits, space, dot, dash, underscore."""
    s = re.sub(r"[^A-Za-z0-9 _.-]+", "", str(s or ""))
    return re.sub(r"\s+", " ", s).strip()[:60]


def guess_font(filename):
    """Family, weight and style guessed from a font file name such as OpenSans-SemiBoldItalic.woff2."""
    stem = os.path.splitext(os.path.basename(str(filename)))[0]
    squashed = re.sub(r"[-_ ]+", "", stem.lower())
    style = "italic" if ("italic" in squashed or "oblique" in squashed) else "normal"
    if "variable" in squashed or "wght" in squashed:
        weight = "100 900"
    else:
        weight = next((w for word, w in _WEIGHT_WORDS if word in squashed), "400")
    keep = []
    for part in re.split(r"[-_ \[\]()]+", stem):
        low = part.lower()
        if not low:
            continue
        if (any(low.startswith(word) for word, _ in _WEIGHT_WORDS) or low.startswith(("italic", "oblique", "variable", "webfont"))
                or re.fullmatch(r"v?\d+|wght|ital|vf|latin|subset|opsz", low)):
            break
        keep.append(part)
    fam = re.sub(r"(?<=[a-z])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])", " ", " ".join(keep) or stem)
    return clean_family(fam) or "Custom font", weight, style


def clean_brand(d, current=None):
    out = copy.deepcopy(BRAND_DEFAULTS)
    for src in (current, d):
        if isinstance(src, dict):
            out.update({k: copy.deepcopy(v) for k, v in src.items() if k in BRAND_DEFAULTS})
    out["logo"] = str(out["logo"] or "").strip()[:400]
    out["logo_alt"] = str(out["logo_alt"] or "").strip()[:120]
    if out["logo_place"] not in LOGO_PLACES:
        out["logo_place"] = "left"
    out["logo_height"] = _clamp_int(out["logo_height"], 16, 400, 48)
    out["footer_height"] = _clamp_int(out["footer_height"], 12, 200, 32)
    out["logo_footer"] = bool(out["logo_footer"])
    out["favicon"] = bool(out["favicon"])
    fonts, seen = [], set()
    for f in out["fonts"] if isinstance(out["fonts"], list) else []:
        if not isinstance(f, dict):
            continue
        path = str(f.get("file") or "").strip()
        if not FONT_PATH.match(path) or path in seen:
            continue
        g_fam, g_weight, g_style = guess_font(path)
        weight = str(f.get("weight") or g_weight)
        fonts.append({"file": path, "family": clean_family(f.get("family")) or g_fam,
                      "weight": weight if weight in FONT_WEIGHTS else "400",
                      "style": "italic" if f.get("style") == "italic" else "normal"})
        seen.add(path)
        if len(fonts) >= 32:
            break
    out["fonts"] = fonts
    families = {f["family"] for f in fonts}
    for key, _, _ in FONT_ROLES:
        fam = clean_family(out[key])
        out[key] = fam if fam in families else ""
    return out


def brand_css(b, root=""):
    """@font-face rules, font picks and logo sizing for layout.css. root leads from the page to
    the site root; it is empty in layout.css itself, which sits at the root."""
    b = clean_brand(b)
    out = []
    for f in b["fonts"]:
        fmt = FONT_EXT[os.path.splitext(f["file"])[1].lower()]
        out.append('@font-face { font-family: "%s"; src: url("%s%s") format("%s"); font-weight: %s; '
                   "font-style: %s; font-display: swap; }" % (f["family"], root, f["file"], fmt, f["weight"], f["style"]))
    roles = ['  --%s: "%s", %s;' % (var, b[key], fallback) for key, var, fallback in FONT_ROLES if b[key]]
    if roles:
        out.append("html:root {\n%s\n}" % "\n".join(roles))
    if b["logo"]:
        out.append("html:root { --logo-height: %dpx; --logo-footer-height: %dpx; }%s"
                   % (b["logo_height"], b["footer_height"], LOGO_CSS))
    if not out:
        return ""
    return "\n/* Logo and fonts, from Settings > Logo and fonts */\n%s\n" % "\n".join(out)


def _logo_src(b, prefix):
    return safe_url(b["logo"], prefix, "src") if b["logo"] else ""


def brand_title(site, prefix, cls="site-title"):
    """The site title link, with the logo where Settings put it."""
    b = clean_brand(site.get("brand"))
    title = site.get("title") or ""
    href = prefix + "index.html"
    src = _logo_src(b, prefix)
    place = b["logo_place"] if src else "none"
    if place in ("none", "banner"):
        return '<a class="%s" href="%s">%s</a>' % (cls, attr(href), esc(title))
    if place == "replace":
        return ('<a class="%s has-logo logo-replace" href="%s"><img class="site-logo" src="%s" alt="%s"></a>'
                % (cls, attr(href), attr(src), attr(b["logo_alt"] or title)))
    img = '<img class="site-logo" src="%s" alt="">' % attr(src)
    text = '<span class="site-title-text">%s</span>' % esc(title)
    return ('<a class="%s has-logo logo-%s" href="%s">%s</a>'
            % (cls, place, attr(href), text + img if place == "right" else img + text))


def brand_banner(site, prefix):
    b = clean_brand(site.get("brand"))
    src = _logo_src(b, prefix)
    if not src or b["logo_place"] != "banner":
        return ""
    return ('<div class="site-banner"><a href="%sindex.html"><img src="%s" alt="%s"></a></div>\n'
            % (attr(prefix), attr(src), attr(b["logo_alt"] or site.get("title") or "")))


def brand_footer(site, prefix):
    b = clean_brand(site.get("brand"))
    src = _logo_src(b, prefix)
    if not src or not b["logo_footer"]:
        return ""
    return ('<a class="footer-logo-link" href="%sindex.html"><img class="footer-logo" src="%s" alt="%s"></a>'
            % (attr(prefix), attr(src), attr(b["logo_alt"] or site.get("title") or "")))


def brand_favicon(site, prefix):
    b = clean_brand(site.get("brand"))
    src = _logo_src(b, prefix)
    if not src or not b["favicon"]:
        return ""
    kind = mimetypes.guess_type(b["logo"].split("?")[0])[0]
    return '<link rel="icon" href="%s"%s>' % (attr(src), ' type="%s"' % attr(kind) if kind else "")


def save_font_file(root, name, data):
    """Store an uploaded font in assets/fonts/ and guess its family, weight and style."""
    stem, ext = os.path.splitext(os.path.basename(str(name)))
    ext = ext.lower()
    if ext not in FONT_EXT:
        raise ApiError("Only font files can be added here (woff2, woff, ttf, otf).")
    if not data:
        raise ApiError("That file is empty.")
    if len(data) > MAX_FONT:
        raise ApiError("That font is over 10 MB. Use a woff2 version or a subset.")
    if not data.startswith(FONT_MAGIC[ext]):
        raise ApiError("That file does not look like a %s font." % ext[1:])
    family, weight, style = guess_font(stem + ext)
    stem = re.sub(r"[^A-Za-z0-9_.-]+", "-", stem).strip("-.") or "font"
    folder = root / "assets" / "fonts"
    folder.mkdir(parents=True, exist_ok=True)
    fn, n = stem + ext, 2
    while (folder / fn).exists():
        fn = "%s-%d%s" % (stem, n, ext)
        n += 1
    (folder / fn).write_bytes(data)
    return {"file": "assets/fonts/" + fn, "family": family, "weight": weight, "style": style}


for _ext, _type in ((".woff2", "font/woff2"), (".woff", "font/woff"), (".ttf", "font/ttf"), (".otf", "font/otf"),
                    (".avif", "image/avif"), (".webp", "image/webp"), (".svg", "image/svg+xml")):
    mimetypes.add_type(_type, _ext)


def special_body(lid, site, prefix, **kw):
    """The body for the Secure portal and Framed layouts, which build their own page frame."""
    if lid == "frame":
        return frame_body(clean_frame(site.get("frame")), prefix=prefix, **kw)
    return portal_body(clean_portal(site.get("secure")), **kw)


SPECIAL_LAYOUTS = ("secure", "frame")

FRAME_CSS = """
/* Site layout, Framed: one framed page with the menu in a column on the left. Theme colors only. */
body.layout-frame { --pt-frame: var(--border); --pt-visited: var(--accent); --pt-highlight: var(--accent); padding-bottom: 1.5rem; }
body.layout-frame .pt-banner {
  background: var(--accent); color: var(--surface); text-align: center;
  font: 600 0.8125rem/1.4 var(--font-ui); letter-spacing: 0.04em; padding: 0.4rem 0.75rem;
}
body.layout-frame .pt-banner.bottom { margin-top: 1.5rem; }
body.layout-frame .pt-warn, body.layout-frame .pt-frame { width: min(var(--pt-width), calc(100% - 2rem)); margin: 1.5rem auto 0; }
body.layout-frame .pt-warn {
  padding: 0.75rem 1rem; background: var(--surface); color: var(--text); text-align: center;
  font: 0.9375rem/1.55 var(--font-ui); border: 1px solid var(--border); border-bottom: 0;
}
body.layout-frame .pt-warn p { margin: 0; }
body.layout-frame .pt-warn p:first-child { font-weight: 600; }
body.layout-frame .pt-warn + .pt-frame { margin-top: 0; }
body.layout-frame .pt-frame {
  border: 1px solid var(--border); background: var(--surface); color: var(--text);
  box-shadow: 0 18px 40px -30px rgba(0, 0, 0, 0.45);
}
body.layout-frame .pt-head {
  display: grid; grid-template-columns: minmax(0, 1fr) auto minmax(0, 1fr); align-items: center; gap: 1rem;
  padding: 1.25rem 1.25rem; background: var(--header-bg); color: var(--header-text); border-bottom: 1px solid var(--border);
}
body.layout-frame .pt-head.solo { grid-template-columns: minmax(0, 1fr); }
body.layout-frame .pt-brand { grid-column: 2; text-align: center; min-width: 0; }
body.layout-frame .pt-head.solo .pt-brand { grid-column: 1; }
body.layout-frame .pt-brand .site-title {
  display: inline-block; font-family: var(--font-heading); font-weight: var(--heading-weight, 700);
  font-size: clamp(1.45rem, 3.4vw, 2.1rem); line-height: 1.15; color: var(--header-text); text-decoration: none;
  text-transform: var(--heading-transform, none); letter-spacing: var(--letter-spacing, 0); overflow-wrap: anywhere;
}
body.layout-frame .pt-brand .tagline { display: block; margin: 0.4rem 0 0; color: var(--muted); }
body.layout-frame .pt-img { min-width: 0; }
body.layout-frame .pt-img.left { grid-column: 1; justify-self: start; }
body.layout-frame .pt-img.right { grid-column: 3; justify-self: end; }
body.layout-frame .pt-img img { display: block; max-width: 160px; max-height: 96px; width: auto; height: auto; }
body.layout-frame .pt-body { display: grid; grid-template-columns: 12rem minmax(0, 1fr); align-items: stretch; }
body.layout-frame .pt-body.no-nav { grid-template-columns: minmax(0, 1fr); }
body.layout-frame .pt-nav {
  min-width: 0; padding: 1.1rem 0.85rem; background: var(--sidebar-bg); color: var(--sidebar-text);
  border-right: 1px solid var(--border); font: 0.9rem/1.45 var(--font-ui);
}
body.layout-frame .pt-nav-title {
  margin: 0 0 0.6rem; padding: 0 0.6rem 0.35rem; border-bottom: 1px solid var(--border);
  color: var(--muted); font: 600 0.75rem/1.3 var(--font-ui); letter-spacing: 0.08em; text-transform: uppercase;
}
body.layout-frame .pt-nav .site-nav { display: block; width: auto; margin: 0; font: inherit; }
body.layout-frame .pt-nav .site-nav ul { display: block; margin: 0; padding: 0; list-style: none; }
body.layout-frame .pt-nav .site-nav li { margin: 0 0 0.1rem; }
body.layout-frame .pt-nav .site-nav a {
  display: block; padding: 0.35rem 0.6rem; border: 0; border-left: 3px solid transparent;
  border-radius: 0 var(--radius) var(--radius) 0; color: var(--sidebar-text); text-decoration: none; background: none;
}
body.layout-frame .pt-nav .site-nav a:hover { background: var(--sidebar-active); }
body.layout-frame .pt-nav .site-nav a[aria-current="page"], body.layout-frame .pt-nav .site-nav a.active {
  color: var(--accent); border-left-color: var(--accent); background: var(--sidebar-active); font-weight: 600;
}
body.layout-frame .pt-body .pt-nav .sidebar a, body.layout-frame .pt-body .pt-nav .sidebar a:visited { color: var(--sidebar-text); }
body.layout-frame .pt-body .pt-nav .sidebar a[aria-current="page"] { color: var(--accent); background: var(--sidebar-active); }
body.layout-frame .pt-note { margin: 1.1rem 0 0; padding: 0 0.6rem; font-size: 0.75rem; color: var(--muted); }
body.layout-frame .pt-main { min-width: 0; padding: 1.5rem 1.75rem 1.75rem; }
body.layout-frame .pt-foot {
  padding: 1rem 1.25rem; border-top: 1px solid var(--border); background: var(--header-bg); color: var(--muted);
  text-align: center; font: 0.85rem/1.5 var(--font-ui);
}
body.layout-frame .pt-foot .site-footer { margin: 0; padding: 0; border: 0; background: none; color: var(--muted); }
body.layout-frame .pt-foot .site-footer > * { max-width: none; margin: 0; padding: 0; }
body.layout-frame .pt-foot .site-footer p { margin: 0; }
@media (max-width: 720px) {
  body.layout-frame .pt-head { grid-template-columns: minmax(0, 1fr); }
  body.layout-frame .pt-brand { grid-column: 1; }
  body.layout-frame .pt-img { display: none; }
  body.layout-frame .pt-body { display: block; }
  body.layout-frame .pt-nav { border-right: 0; border-bottom: 1px solid var(--border); }
  body.layout-frame .pt-main { padding: 1rem; }
}
@media print {
  body.layout-frame .pt-banner, body.layout-frame .pt-warn, body.layout-frame .pt-nav { display: none; }
  body.layout-frame .pt-frame { border: 0; width: auto; box-shadow: none; }
}
"""

FRAME_DESC = ("The Secure portal's page structure with an ordinary look: an optional bar across the top and notice "
              "box, then one framed page with the title row on top, the menu in a column on the left and the footer "
              "along the bottom. Colors and fonts come from the theme. Set its text and images in Settings under "
              "Framed layout.")

# ----------------------------------------------------------------------------
# Text size
#
# Two site-wide settings that work with every theme and layout:
#   scale  makes all text bigger or smaller, as a percentage
#   min    the smallest text the site may show, in pixels (0 means no floor)
# Themes and layouts size text in rem, em and the odd px, in style.css and layout.css. Most of
# it follows the root size, so the scale sets that. For the rest, and for the floor, every rule
# in those two files that sets a font size is repeated in text.css with its size wrapped in
# max(floor, size), px sizes also multiplied by the scale. text.css loads after style.css, so
# with the same selector it wins. It is written on every build, and only when a setting is on.
# ----------------------------------------------------------------------------

TEXT_DEFAULTS = {"scale": 100, "min": 0}
TEXT_FILE = "text.css"
TEXT_MARK = "/* text.css: written by"
_FONT_KEYWORDS = {"inherit", "initial", "unset", "revert", "revert-layer", "smaller", "larger", "xx-small", "x-small",
                  "small", "medium", "large", "x-large", "xx-large", "xxx-large", "math"}
_SIZE_TOKEN = re.compile(r"^(?:\d*\.)?\d+(?:px|rem|em|%|pt|pc|vw|vh|vmin|vmax|ch|ex|lh|rlh)$", re.I)
_SIZE_FUNC = re.compile(r"^(?:calc|clamp|min|max)\(.*\)$", re.I | re.S)


def clean_text(d, current=None):
    out = dict(TEXT_DEFAULTS)
    for src in (current, d):
        if isinstance(src, dict):
            out.update({k: v for k, v in src.items() if k in TEXT_DEFAULTS})
    try:
        out["scale"] = max(70, min(200, int(out["scale"])))
    except (TypeError, ValueError):
        out["scale"] = 100
    try:
        n = int(out["min"])
        out["min"] = 0 if n <= 0 else max(9, min(28, n))
    except (TypeError, ValueError):
        out["min"] = 0
    return out


def text_active(t):
    t = clean_text(t)
    return t["scale"] != 100 or t["min"] > 0


def _css_split(s, seps):
    """Split s on any char in seps that sits outside brackets and quotes."""
    out, buf, depth, quote = [], [], 0, ""
    for ch in s:
        if quote:
            buf.append(ch)
            if ch == quote:
                quote = ""
            continue
        if ch in "\"'":
            quote = ch
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(0, depth - 1)
        elif ch in seps and depth == 0:
            out.append("".join(buf))
            buf = []
            if not ch.isspace():
                out.append(ch)
            continue
        buf.append(ch)
    out.append("".join(buf))
    return [x for x in (y.strip() for y in out) if x]


def _font_size_value(prop, value):
    """The font size a font or font-size declaration sets, or "" when it sets none we can use."""
    value = value.strip()
    if not value or "!important" in value.lower():
        return ""
    if prop == "font-size":
        if value.lower() in _FONT_KEYWORDS:
            return ""
        return value if (_SIZE_TOKEN.match(value) or _SIZE_FUNC.match(value) or value.lower().startswith("var(")) else ""
    toks = _css_split(value, " \t\n/")
    for i, tok in enumerate(toks):
        if tok == "/":
            continue
        if _SIZE_TOKEN.match(tok) or _SIZE_FUNC.match(tok):
            return tok
        if tok.lower().startswith("var(") and i + 1 < len(toks) and toks[i + 1] == "/":
            return tok
    return ""


def _css_rules(css):
    """(at-rule preludes, selector, body) for every plain style rule, inside @media and @supports
    blocks too. Keyframes, font faces and other at-rules are skipped."""
    css = re.sub(r"/\*.*?\*/", "", css, flags=re.S)
    rules, stack, buf, quote = [], [], [], ""
    for ch in css:
        if quote:
            buf.append(ch)
            if ch == quote:
                quote = ""
            continue
        if ch in "\"'":
            quote = ch
            buf.append(ch)
        elif ch == "{":
            pre = "".join(buf).strip()
            buf = []
            if pre.lower().startswith(("@media", "@supports", "@container", "@layer")):
                stack.append(("at", pre))
            elif pre.startswith("@") or any(k == "skip" for k, _ in stack) or any(k == "rule" for k, _ in stack):
                stack.append(("skip", pre))
            else:
                stack.append(("rule", pre))
        elif ch == "}":
            if stack:
                kind, pre = stack.pop()
                if kind == "rule" and pre:
                    rules.append((tuple(p for k, p in stack if k == "at"), pre, "".join(buf)))
            buf = []
        elif ch == ";" and not stack:
            buf = []
        else:
            buf.append(ch)
    return rules


def _scaled(size, factor):
    """px and pt sizes do not follow the root size, so they get the scale too."""
    if factor == 1 or not re.search(r"\d(?:px|pt)\b", size):
        return size
    return "calc(%s * var(--text-scale))" % size


def text_css(css, t):
    """text.css for the given stylesheet text (layout.css plus style.css), or "" when off."""
    t = clean_text(t)
    if not text_active(t):
        return ""
    factor = t["scale"] / 100.0
    floor = "%dpx" % t["min"] if t["min"] else "0px"
    out = ["%s %s on every build from Settings > Text size, so edits here are lost. */" % (TEXT_MARK, APP),
           ":root { --text-scale: %s; --text-min: %s; }" % (("%.2f" % factor).rstrip("0").rstrip("."), floor),
           "html { font-size: max(var(--text-min), calc(var(--base-size, 16px) * var(--text-scale))); }"]
    for ats, sel, body in _css_rules(css):
        if sel.strip().lower() in ("html", ":root"):
            continue
        size = ""
        for decl in _css_split(body, ";"):
            if decl == ";" or ":" not in decl:
                continue
            prop, _, val = decl.partition(":")
            prop = prop.strip().lower()
            if prop in ("font", "font-size"):
                v = _font_size_value(prop, val)
                if v or prop == "font-size":
                    size = v
        if not size:
            continue
        rule = "%s { font-size: max(var(--text-min), %s); }" % (sel, _scaled(size, factor))
        for at in reversed(ats):
            rule = "%s { %s }" % (at, rule)
        out.append(rule)
    return "\n".join(out) + "\n"



SECURE_TOOL_CSS = """
/* StoryGen pages inside the Secure portal frame */
body.layout-secure .pt-main > main, body.layout-secure .pt-main .wrap { max-width: none; margin: 0; padding: 0; }
body.layout-secure .pt-main .content { max-width: none; margin: 0; padding: 0; background: none; border: 0; border-radius: 0; box-shadow: none; }
body.layout-secure .pt-main .reading { display: block; min-height: 0; }
body.layout-secure .pt-main .reading main { padding: 0; }
body.layout-secure .pt-main .chapters-nav {
  position: static; height: auto; max-height: none; min-height: 0; margin: 0 0 1.25rem;
  border: 1px solid var(--pt-frame); border-radius: 0;
}
"""

# chapters: "side" keeps the chapter sidebar, "solo" drops it (book adds a Contents dropdown,
# serial adds navigation above the chapter). updates_first: latest chapters lead the library.
# featured: the first story is shown large. backdrop: story pages open on a blurred cover.
LAYOUTS = {
    "classic": {"label": "Classic", "chapters": "side", "css": "",
                "desc": "A header bar, a shelf of stories on the library page and the chapter list in a sidebar. This is how StoryGen has always looked."},
    "book": {"label": "Book", "chapters": "solo", "drop": True, "css": LAYOUT_BOOK_CSS,
             "desc": "Each chapter sits on a paper page with no sidebar and a Contents dropdown at the top. The library reads like a catalog."},
    "shelf": {"label": "Bookshelf", "chapters": "side", "css": LAYOUT_SHELF_CSS,
              "desc": "The library is a wall of covers. Story pages open with a large cover and the chapters as tiles."},
    "serial": {"label": "Serial", "chapters": "solo", "pager_top": True, "updates_first": True, "css": LAYOUT_SERIAL_CSS,
               "desc": "Made for web serials: a colored header, the latest chapters first, and previous, index and next links above and below every chapter."},
    "spotlight": {"label": "Spotlight", "chapters": "side", "featured": True, "backdrop": True, "css": LAYOUT_SPOTLIGHT_CSS,
                  "desc": "The first story fills the top of the library with a read button. Story pages open on a blurred copy of the cover."},
    "secure": {"label": "Secure portal", "chapters": "side", "css": PORTAL_CSS + SECURE_TOOL_CSS, "desc": PORTAL_DESC},
    "frame": {"label": "Framed", "chapters": "side", "css": FRAME_CSS + SECURE_TOOL_CSS.replace("layout-secure", "layout-frame"),
              "desc": FRAME_DESC},
}
DEFAULT_LAYOUT = "classic"


def layout_of(cfg):
    lid = cfg["site"].get("layout")
    return lid if lid in LAYOUTS else DEFAULT_LAYOUT


def _layout_css_base(lid):
    lay = LAYOUTS[lid]
    return (
        "/*\n  layout.css: written by %s on every build, so edits here are lost.\n"
        "  Layout: %s. Pick another one under \"Layout and CSS\" in the editor.\n"
        "  Your own rules go in style.css, which loads after this file and wins any tie.\n*/\n%s%s"
        % (APP, lay["label"], LAYOUT_SHARED_CSS + STORY_COLLAPSE_CSS, lay["css"])
    )


def layout_css(lid, cfg=None, root=""):
    text = _layout_css_base(lid)
    site = cfg.get("site") if isinstance(cfg, dict) and isinstance(cfg.get("site"), dict) else {}
    if lid == "secure":
        text += portal_vars_css(clean_portal(site.get("secure")))
    elif lid == "frame":
        text += frame_vars_css(clean_frame(site.get("frame")))
    return text + brand_css(site.get("brand"), root)


def layout_list():
    return [{"id": k, "label": v["label"], "desc": v["desc"]} for k, v in LAYOUTS.items()]

# ----------------------------------------------------------------------------
# Seed content
# ----------------------------------------------------------------------------

HOME_MD = """Welcome. This is the library page. Edit it with **Library page** in the editor,
then add your first story.
"""

SAMPLE_MD = """The lamp had been out for three days before anyone on shore thought to ask why.

Mara climbed the stairs anyway, the way she had every evening since the spring, counting
the turns because counting kept her from listening. Ninety-two steps. At the top, the glass
was cold and clean and entirely dark.

* * *

She lit it herself, in the end, with a match and a great deal of swearing, and when the
beam swung out across the water something out there swung back.
"""

ABOUT_MD = """A line or two about you and what you write.

You can put contact details, a mailing list link, or a note about reposting here.
"""


# ----------------------------------------------------------------------------
# Model
# ----------------------------------------------------------------------------

SITE_BOOLS = ("rss", "sitemap", "noindex", "dropcap", "wordcount", "reading_time", "updates")


def default_cfg(title):
    return {
        "version": 1,
        "site": {
            "title": title or "My stories",
            "tagline": "",
            "author": "",
            "footer": "&copy; {year} {author}. All rights reserved.",
            "lang": "en",
            "url": "",
            "description": "",
            "prose": "indented",
            "dropcap": True,
            "wordcount": True,
            "reading_time": True,
            "updates": True,
            "rss": False,
            "sitemap": False,
            "noindex": False,
            "wpm": 240,
            "layout": DEFAULT_LAYOUT,
        },
        "pages": [],
        "stories": [],
        "generated": [],
    }


def today():
    return datetime.date.today().isoformat()


def title_from_name(name):
    t = re.sub(r"\s+", " ", re.sub(r"[-_]+", " ", str(name))).strip()
    return (t[:1].upper() + t[1:]) if t else "Untitled"


def first_h1(text):
    for line in text.splitlines()[:30]:
        if not line.strip():
            continue
        m = re.match(r"^\s{0,3}#\s+(.+?)\s*#*\s*$", line)
        return m.group(1).strip() if m else ""
    return ""


def strip_title_h1(text, title):
    """Drop a leading '# Title' line that repeats the chapter title, since the page adds its own."""
    lines = text.split("\n")
    for i, line in enumerate(lines):
        if not line.strip():
            continue
        m = re.match(r"^\s{0,3}#\s+(.+?)\s*#*\s*$", line)
        if m and m.group(1).strip().lower() == title.strip().lower():
            return "\n".join(lines[i + 1:])
        return text
    return text


def file_date(path):
    try:
        return datetime.date.fromtimestamp(path.stat().st_mtime).isoformat()
    except OSError:
        return today()


def rename_path(src, dst):
    """Rename that also works for case-only changes on case-insensitive file systems."""
    if src == dst:
        return
    tmp = src.with_name(src.name + ".sg-rename")
    os.replace(src, tmp)
    os.replace(tmp, dst)


def plain_text(html_):
    t = re.sub(r"<(script|style)\b.*?</\1>", " ", html_, flags=re.S | re.I)
    t = re.sub(r"<[^>]+>", " ", t)
    return re.sub(r"\s+", " ", _unescape(t)).strip()


def count_words(markdown):
    t = plain_text(Markdown("").render(str(markdown or "")))
    return len(re.findall(r"[^\s]+", t))


def nice_words(n):
    if n >= 1000:
        return "%s words" % ("{:,}".format(int(round(n / 100.0) * 100)))
    return "1 word" if n == 1 else "%d words" % n


def reading_time(words, wpm):
    mins = max(1, int(round(words / float(max(60, wpm)))))
    if mins < 60:
        return "%d min read" % mins
    h, m = divmod(mins, 60)
    return "%dh %02dm read" % (h, m)


def clean_genres(raw, known=None):
    items = raw if isinstance(raw, list) else str(raw or "").split(",")
    known_by = {slugify(k): k for k in sorted(known or [])}  # a spelling another story uses wins
    out, seen = [], {}
    for g in items:
        g = re.sub(r"\s+", " ", str(g)).strip(" ,")[:40]
        if not g or not slugify(g):
            continue
        key = slugify(g)
        if key in seen:
            continue
        seen[key] = True
        out.append(known_by.get(key, g))
    return out[:8]


def visible_stories(cfg):
    return [s for s in cfg["stories"] if not s.get("draft")]


def visible_chapters(story):
    return [c for c in story.get("chapters", []) if not c.get("draft")]


def genre_map(cfg):
    out = {}
    for s in visible_stories(cfg):
        for g in s.get("genres", []):
            out.setdefault(slugify(g), {"name": g, "stories": []})["stories"].append(s)
    return dict(sorted(out.items()))


def write_if_changed(path, text):
    if path.is_file() and read_text(path) == text:
        return
    write_text(path, text)


class Library:
    def __init__(self, root):
        self.root = root
        self.meta = root / META_DIR
        self.cfg = None

    # ---- paths
    def home_md(self):
        return self.meta / "home.md"

    def page_md(self, slug):
        return self.meta / "pages" / (slug + ".md")

    def story_dir(self, s):
        return self.meta / "stories" / s

    def story_md(self, s):
        return self.story_dir(s) / "_index.md"

    def chapter_md(self, s, c):
        return self.story_dir(s) / (c + ".md")

    def css_path(self):
        return self.root / "style.css"

    # ---- load and save
    def load(self):
        f = self.meta / "config.json"
        if f.exists():
            try:
                self.cfg = json.loads(f.read_text(encoding="utf-8"))
            except ValueError as e:
                raise ApiError("The settings file %s is not valid JSON (%s). Fix or remove it." % (f, e))
        else:
            self.cfg = default_cfg(title_from_name(self.root.name))
            write_text(self.home_md(), HOME_MD)
            write_text(self.page_md("about"), ABOUT_MD)
            self.cfg["pages"].append({"slug": "about", "title": "About", "description": ""})
            write_text(self.story_md("the-lighthouse"), SAMPLE_MD)
            self.cfg["stories"].append({
                "slug": "the-lighthouse", "title": "The Lighthouse", "subtitle": "", "author": "",
                "status": "complete", "kind": "single", "blurb": "A sample short story. Delete it when you add your own.",
                "cover": "", "genres": ["Sample"], "warnings": "", "series": "", "series_no": "",
                "started": today(), "completed": today(), "draft": False, "description": "", "chapters": [],
            })
        (self.root / "assets").mkdir(parents=True, exist_ok=True)
        if not self.css_path().exists():
            write_text(self.css_path(), default_css("paperback"))
        self.normalize()
        self.rescan()
        self.save_cfg()
        self.build()

    undo = None  # the settings as they were before the request being handled, until something is saved

    def save_cfg(self):
        self.undo = None
        write_text(self.meta / "config.json", json.dumps(self.cfg, indent=2, ensure_ascii=False) + "\n")

    def normalize(self):
        c = self.cfg if isinstance(self.cfg, dict) else {}
        self.cfg = c
        d = default_cfg("")
        if not isinstance(c.get("site"), dict):
            c["site"] = {}
        for k, v in d["site"].items():
            c["site"].setdefault(k, v)
        c["site"]["secure"] = clean_portal(c["site"].get("secure"))
        c["site"]["frame"] = clean_frame(c["site"].get("frame"))
        c["site"]["text"] = clean_text(c["site"].get("text"))
        if c["site"].get("prose") not in ("indented", "spaced"):
            c["site"]["prose"] = "indented"
        try:
            c["site"]["wpm"] = max(60, min(1000, int(c["site"].get("wpm") or 240)))
        except (TypeError, ValueError):
            c["site"]["wpm"] = 240
        if not isinstance(c.get("generated"), list):
            c["generated"] = []
        pages, seen = [], set()
        for p in c.get("pages") if isinstance(c.get("pages"), list) else []:
            if not isinstance(p, dict) or not slugify(p.get("slug", "")) or p["slug"] in seen:
                continue
            p["slug"] = slugify(p["slug"])
            seen.add(p["slug"])
            p["title"] = str(p.get("title") or title_from_name(p["slug"]))
            p["description"] = str(p.get("description") or "")
            pages.append(p)
        c["pages"] = pages
        stories, sseen = [], set()
        for s in c.get("stories") if isinstance(c.get("stories"), list) else []:
            if not isinstance(s, dict) or not slugify(s.get("slug", "")) or s["slug"] in sseen:
                continue
            s["slug"] = slugify(s["slug"])
            sseen.add(s["slug"])
            s["title"] = str(s.get("title") or title_from_name(s["slug"]))
            for k in ("subtitle", "author", "blurb", "cover", "warnings", "series", "series_no", "description"):
                s[k] = str(s.get(k) or "")
            s["status"] = s.get("status") if s.get("status") in STATUS_LABELS else "ongoing"
            s["kind"] = "single" if s.get("kind") == "single" else "chaptered"
            s["genres"] = clean_genres(s.get("genres"))
            s["draft"] = bool(s.get("draft"))
            s["started"] = clean_date(s.get("started"))
            s["completed"] = str(s.get("completed") or "")
            chs, cseen = [], set()
            for ch in s.get("chapters") if isinstance(s.get("chapters"), list) else []:
                if not isinstance(ch, dict) or not slugify(ch.get("slug", "")) or ch["slug"] in cseen:
                    continue
                cseen.add(ch["slug"])
                ch["title"] = str(ch.get("title") or title_from_name(ch["slug"]))
                ch["note"] = str(ch.get("note") or "")
                ch["draft"] = bool(ch.get("draft"))
                ch["date"] = clean_date(ch.get("date"))
                ch["words"] = int(ch.get("words") or 0)
                chs.append(ch)
            s["chapters"] = chs
            stories.append(s)
        c["stories"] = stories

    def state(self):
        return {
            "folder": str(self.root),
            "site": self.cfg["site"],
            "secure_defaults": PORTAL_DEFAULTS,
            "frame_defaults": FRAME_DEFAULTS,
            "pages": self.cfg["pages"],
            "stories": self.cfg["stories"],
            "statuses": [{"id": k, "label": v} for k, v in STATUSES],
            "genres": sorted({g for s in self.cfg["stories"] for g in s.get("genres", [])}, key=str.lower),
            "themes": theme_list(),
            "layouts": layout_list(),
        }

    # ---- lookups
    def find_story(self, slug, cfg=None):
        return next((s for s in (cfg or self.cfg)["stories"] if s["slug"] == slug), None)

    def get_story(self, slug):
        s = self.find_story(slug)
        if not s:
            raise ApiError("That story does not exist.", 404)
        return s

    def get_chapter(self, sslug, cslug):
        s = self.get_story(sslug)
        c = next((x for x in s["chapters"] if x["slug"] == cslug), None)
        if not c:
            raise ApiError("That chapter does not exist.", 404)
        return s, c

    def find_page(self, slug):
        return next((p for p in self.cfg["pages"] if p["slug"] == slug), None)

    def unique_story_slug(self, base, exclude=None):
        base = slugify(base) or "story"
        taken = ({s["slug"] for s in self.cfg["stories"] if s["slug"] != exclude}
                 | {p["slug"] for p in self.cfg["pages"]} | RESERVED_SLUGS)
        slug, n = base, 2
        while slug in taken or (slug != exclude and (self.meta / "stories" / slug).exists()):
            slug = "%s-%d" % (base, n)
            n += 1
        return slug

    def unique_page_slug(self, base, exclude=None):
        base = slugify(base) or "page"
        taken = ({p["slug"] for p in self.cfg["pages"] if p["slug"] != exclude}
                 | {s["slug"] for s in self.cfg["stories"]} | RESERVED_SLUGS)
        slug, n = base, 2
        while slug in taken:
            slug = "%s-%d" % (base, n)
            n += 1
        return slug

    def unique_chapter_slug(self, story, base, exclude=None):
        base = slugify(base) or "chapter"
        taken = {c["slug"] for c in story["chapters"] if c["slug"] != exclude} | {"index", "_index"}
        slug, n = base, 2
        while slug in taken or (slug != exclude and self.chapter_md(story["slug"], slug).exists()):
            slug = "%s-%d" % (base, n)
            n += 1
        return slug

    def to_trash(self, path):
        if not path.exists():
            return
        stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
        dest = self.meta / "trash" / ("%s-%s" % (stamp, path.name))
        dest.parent.mkdir(parents=True, exist_ok=True)
        n = 2
        while dest.exists():
            dest = dest.with_name("%s-%s-%d" % (stamp, path.name, n))
            n += 1
        shutil.move(str(path), str(dest))

    # ---- rescan
    def rescan(self):
        base = self.meta / "stories"
        base.mkdir(parents=True, exist_ok=True)
        result = {"stories_added": 0, "chapters_added": 0, "chapters_removed": 0}
        known = {s["slug"] for s in self.cfg["stories"]}
        for d in sorted(base.iterdir(), key=lambda p: p.name.lower()):
            if not d.is_dir() or d.is_symlink() or d.name.startswith(".") or d.name in known:
                continue
            slug = self.unique_story_slug(d.name, exclude=d.name if slugify(d.name) == d.name else None)
            if slug != d.name:
                if (base / slug).exists() and not (base / slug).samefile(d):
                    continue
                rename_path(d, base / slug)
            self.cfg["stories"].append({
                "slug": slug, "title": title_from_name(d.name), "subtitle": "", "author": "", "status": "ongoing",
                "kind": "chaptered", "blurb": "", "cover": "", "genres": [], "warnings": "", "series": "",
                "series_no": "", "started": today(), "completed": "", "draft": False, "description": "", "chapters": [],
            })
            known.add(slug)
            result["stories_added"] += 1

        for st in self.cfg["stories"]:
            d = self.story_dir(st["slug"])
            d.mkdir(parents=True, exist_ok=True)
            chs = {c["slug"]: c for c in st["chapters"]}
            for f in sorted(md_files(d), key=lambda p: p.name.lower()):
                if f.name == "_index.md" or f.name.startswith("."):
                    continue
                if f.stem in chs:
                    continue
                orig = f.stem
                slug = orig if slugify(orig) == orig and orig not in ("index", "_index") else None
                if slug is None:
                    slug = self.unique_chapter_slug(st, orig)
                    target = self.chapter_md(st["slug"], slug)
                    if target.exists() and not target.samefile(f):
                        continue
                    rename_path(f, target)
                    f = target
                ch = {"slug": slug, "title": first_h1(read_text(f)) or title_from_name(orig), "date": file_date(f),
                      "draft": False, "note": "", "words": 0}
                st["chapters"].append(ch)
                chs[slug] = ch
                result["chapters_added"] += 1
            keep = [c for c in st["chapters"] if self.chapter_md(st["slug"], c["slug"]).is_file()]
            result["chapters_removed"] += len(st["chapters"]) - len(keep)
            st["chapters"] = keep
            if st["chapters"] and st["kind"] == "single":
                st["kind"] = "chaptered"
        return result

    def api_rescan(self):
        r = self.rescan()
        self.save_cfg()
        self.build()
        return r

    # ---- rendering helpers
    def body_classes(self, cfg, extra):
        site = cfg["site"]
        cls = ["prose-" + site.get("prose", "indented")] + extra
        if site.get("dropcap"):
            cls.append("dropcap")
        return " ".join(cls)

    def nav_html(self, cfg, prefix, current):
        items = ['<li><a href="%sindex.html"%s>Library</a></li>' % (prefix, ' aria-current="page"' if current == "library" else "")]
        for p in cfg["pages"]:
            items.append('<li><a href="%s%s.html"%s>%s</a></li>'
                         % (prefix, p["slug"], ' aria-current="page"' if current == p["slug"] else "", esc(p["title"])))
        return '<nav class="site-nav" aria-label="Main"><ul>%s</ul></nav>' % "".join(items)

    def story_facts(self, cfg, story, prefix, words=None, chapters=None):
        site = cfg["site"]
        out = ['<li><span class="tag status">%s</span></li>' % esc(STATUS_LABELS[story["status"]])]
        for g in story.get("genres", []):
            out.append('<li><a class="tag" href="%sgenre/%s.html">%s</a></li>' % (prefix, slugify(g), esc(g)))
        if chapters is not None and story["kind"] == "chaptered":
            out.append("<li>%d chapter%s</li>" % (chapters, "" if chapters == 1 else "s"))
        if words and site.get("wordcount"):
            out.append("<li>%s</li>" % esc(nice_words(words)))
        if words and site.get("reading_time"):
            out.append("<li>%s</li>" % esc(reading_time(words, site.get("wpm", 240))))
        if story.get("series"):
            label = story["series"] + (" #%s" % story["series_no"] if story.get("series_no") else "")
            out.append("<li>%s</li>" % esc(label))
        return '<ul class="facts">%s</ul>' % "".join(out)

    def chapters_nav(self, cfg, story, prefix, current=None):
        chs = visible_chapters(story)
        author = story.get("author") or cfg["site"].get("author") or ""
        items = []
        for c in chs:
            items.append('<li><a href="%s.html"%s>%s</a></li>'
                         % (c["slug"], ' aria-current="page"' if c["slug"] == current else "", esc(c["title"])))
        return (
            '<nav class="chapters-nav" aria-label="Chapters">\n'
            '<a class="in-story" href="index.html">%s</a>%s\n<ol>\n%s\n</ol>\n'
            '<a class="all-stories" href="%sindex.html">All stories</a>\n</nav>'
            % (esc(story["title"]), '<span class="by">%s</span>' % esc(author) if author else "",
               "\n".join(items) or '<li class="empty">No chapters yet.</li>', prefix)
        )

    def doc(self, cfg, *, prefix, body_class, title, desc, rel, main_html, current="", css=None, base=None,
            og_type="website", when="", image=""):
        site = cfg["site"]
        st = site["title"]
        full = st if not title or title == st else "%s | %s" % (title, st)
        desc = re.sub(r"\s+", " ", (desc or "")).strip()[:300]
        canonical = abs_url(site.get("url"), rel)
        img = resolve_img(site, image)
        head = ['<meta charset="utf-8">']
        if base:
            head.append('<base href="%s">' % attr(base))
        head.append('<meta name="viewport" content="width=device-width, initial-scale=1">')
        fav = brand_favicon(site, prefix)
        if fav:
            head.append(fav)
        head.append("<title>%s</title>" % esc(full))
        if desc:
            head.append('<meta name="description" content="%s">' % attr(desc))
        if site.get("author"):
            head.append('<meta name="author" content="%s">' % attr(site["author"]))
        if canonical:
            head.append('<link rel="canonical" href="%s">' % attr(canonical))
        if site.get("noindex"):
            head.append('<meta name="robots" content="noindex, follow">')
        head.append('<meta property="og:type" content="%s">' % og_type)
        head.append('<meta property="og:title" content="%s">' % attr(title or st))
        head.append('<meta property="og:site_name" content="%s">' % attr(st))
        if desc:
            head.append('<meta property="og:description" content="%s">' % attr(desc))
        if canonical:
            head.append('<meta property="og:url" content="%s">' % attr(canonical))
        if img:
            head.append('<meta property="og:image" content="%s">' % attr(img))
        if og_type == "article" and when:
            head.append('<meta property="article:published_time" content="%s">' % attr(when))
        head.append('<meta name="twitter:card" content="%s">' % ("summary_large_image" if img else "summary"))
        if site.get("rss") and site.get("url"):
            head.append('<link rel="alternate" type="application/rss+xml" title="%s" href="%srss">' % (attr(st), prefix))
        lid = layout_of(cfg)
        if css is None:
            head.append('<link rel="stylesheet" href="%slayout.css">' % prefix)
            head.append('<link rel="stylesheet" href="%sstyle.css">' % prefix)
            if text_active(site.get("text")):
                head.append('<link rel="stylesheet" href="%s%s">' % (prefix, TEXT_FILE))
        else:
            full = layout_css(lid, cfg, prefix) + "\n" + css
            full += "\n" + text_css(full, site.get("text"))
            head.append("<style>\n%s\n</style>" % full.replace("</", "<\\/"))
        body_class = "layout-%s %s" % (lid, body_class)
        tagline = '\n<span class="tagline">%s</span>' % esc(site["tagline"]) if site.get("tagline") else ""
        foot = (site.get("footer", "").replace("{year}", str(datetime.date.today().year))
                .replace("{title}", st).replace("{author}", site.get("author") or st))
        footer = ""
        flogo = brand_footer(site, prefix)
        if foot.strip() or flogo:
            footer = ('\n<footer class="site-footer"><div class="wrap">%s%s</div></footer>'
                      % (flogo, "<p>%s</p>" % Markdown(prefix).inline(foot) if foot.strip() else ""))
        if lid in SPECIAL_LAYOUTS:
            brand = brand_banner(site, prefix) + brand_title(site, prefix) + tagline
            nav = self.nav_html(cfg, prefix, current)
            side = bool(nav.strip())
            if side:
                main_html = collapse_button("in-main always") + "\n" + main_html
            inner = special_body(lid, site, prefix, title=st, brand=brand,
                                nav=nav, main=main_html, footer=footer)
            return ('<!DOCTYPE html>\n<html lang="%s">\n<head>\n%s\n</head>\n<body class="%s">\n'
                    '<a class="skip" href="#read">Skip to content</a>\n%s%s\n</body>\n</html>\n'
                    % (attr(site.get("lang") or "en"), "\n".join(head), attr(body_class),
                       page_scripts(side, main_html), inner))
        side = '<div class="reading">' in main_html
        if side:
            main_html = main_html.replace('<main id="read">', '<main id="read">\n' + collapse_button("in-main"), 1)
        return (
            '<!DOCTYPE html>\n<html lang="%s">\n<head>\n%s\n</head>\n<body class="%s">\n'
            '<a class="skip" href="#read">Skip to content</a>\n%s'
            '<input type="checkbox" id="nav-toggle" class="nav-toggle" aria-label="Show menu">\n'
            '<header class="site-header">%s<div class="wrap">\n'
            '%s%s\n'
            '<label for="nav-toggle" class="nav-button">Menu</label>\n%s\n</div></header>\n%s%s\n</body>\n</html>\n'
            % (attr(site.get("lang") or "en"), "\n".join(head), attr(body_class), page_scripts(side, main_html),
               brand_banner(site, prefix),
               brand_title(site, prefix), tagline, self.nav_html(cfg, prefix, current), main_html, footer)
        )

    # ---- pages
    def render_library(self, cfg, markdown, css=None, base=None):
        site = cfg["site"]
        M = Markdown("")
        intro = M.render(markdown)
        stories = visible_stories(cfg)
        lay = LAYOUTS[layout_of(cfg)]
        cards = []
        for n, s in enumerate(stories):
            words = self.story_words(cfg, s)
            src = self.cover_src(s, "")
            cover = ('<img class="cover" src="%s" alt="Cover of %s" loading="lazy">' % (attr(src), attr(s["title"]))
                     if src else '<span class="cover none">%s</span>' % esc(s["title"]))
            blurb = '<p>%s</p>' % esc(s["blurb"]) if s.get("blurb") else ""
            sub = '<p class="subtitle">%s</p>' % esc(s["subtitle"]) if s.get("subtitle") else ""
            featured = bool(lay.get("featured")) and n == 0
            button = ""
            if featured:
                chs = visible_chapters(s)
                first = "%s/%s.html" % (s["slug"], chs[0]["slug"]) if s["kind"] == "chaptered" and chs else "%s/index.html" % s["slug"]
                button = '<p><a class="read-button" href="%s">Start reading</a></p>\n' % attr(first)
            cards.append(
                '<article class="book%s">\n<a href="%s/index.html" tabindex="-1" aria-hidden="true">%s</a>\n<div>\n'
                '<h2><a href="%s/index.html">%s</a></h2>\n%s%s%s%s</div>\n</article>'
                % (" featured" if featured else "", s["slug"], cover, s["slug"], esc(s["title"]), sub, blurb,
                   self.story_facts(cfg, s, "", words, len(visible_chapters(s))), button)
            )
        parts = ['<div class="plain" id="read">']
        if intro:
            parts.append('<div class="prose library-intro">%s</div>' % intro)
        shelf_at = len(parts)
        if cards:
            parts.append('<h2 class="section-title">Stories</h2>\n<div class="shelf">\n%s\n</div>' % "\n".join(cards))
        else:
            parts.append('<p class="empty">No stories yet.</p>')
        if site.get("updates"):
            recent = self.recent_chapters(cfg, 6)
            if recent:
                lis = []
                for s, c in recent:
                    lis.append('<li><a href="%s/%s.html">%s</a><span class="when">%s, %s</span></li>'
                               % (s["slug"], c["slug"], esc(c["title"]), esc(s["title"]), esc(nice_date(c["date"]))))
                updates = '<h2 class="section-title">Latest chapters</h2>\n<ul class="updates">\n%s\n</ul>' % "\n".join(lis)
                if lay.get("updates_first"):
                    parts.insert(shelf_at, updates)
                else:
                    parts.append(updates)
        parts.append("</div>")
        desc = site.get("description") or site.get("tagline") or auto_summary(intro)
        return self.doc(cfg, prefix="", body_class=self.body_classes(cfg, ["page-library"]), title="", desc=desc,
                        rel="index.html", main_html="\n".join(parts), current="library", css=css, base=base)

    def render_page(self, cfg, page, markdown, css=None, base=None):
        M = Markdown("")
        body = M.render(markdown)
        main = ('<div class="plain" id="read">\n<article class="prose page-body">\n<h1>%s</h1>\n%s\n</article>\n</div>'
                % (esc(page["title"]), body))
        desc = page.get("description") or auto_summary(body) or cfg["site"].get("description", "")
        return self.doc(cfg, prefix="", body_class=self.body_classes(cfg, ["page-" + page["slug"]]),
                        title=page["title"], desc=desc, rel=page["slug"] + ".html", main_html=main,
                        current=page["slug"], css=css, base=base)

    @staticmethod
    def cover_src(story, prefix):
        """The cover as a usable URL, or empty when it is missing or not a safe image path."""
        url = fix_url(story.get("cover", ""), prefix) if story.get("cover") else ""
        return "" if url in ("", "#") else url

    def story_words(self, cfg, story):
        if story["kind"] == "single":
            return story.get("words", 0)
        return sum(c.get("words", 0) for c in visible_chapters(story))

    def recent_chapters(self, cfg, limit):
        rows = [(s, c) for s in visible_stories(cfg) for c in visible_chapters(s)]
        rows.sort(key=lambda x: (x[1]["date"], x[1]["title"]), reverse=True)
        return rows[:limit]

    def render_story(self, cfg, story, markdown, css=None, base=None):
        site = cfg["site"]
        prefix = "../"
        M = Markdown(prefix)
        body = M.render(markdown)
        chs = visible_chapters(story)
        words = story.get("words", 0) if story["kind"] == "single" else sum(c.get("words", 0) for c in chs)
        author = story.get("author") or site.get("author") or ""
        lay = LAYOUTS[layout_of(cfg)]
        cover_src = self.cover_src(story, prefix)
        head = ['<div class="story-head%s">' % ("" if cover_src else " no-cover")]
        if cover_src:
            head.append('<img class="cover" src="%s" alt="Cover of %s">' % (attr(cover_src), attr(story["title"])))
        head.append('<div class="about">\n<h1>%s</h1>' % esc(story["title"]))
        if story.get("subtitle"):
            head.append('<p class="subtitle">%s</p>' % esc(story["subtitle"]))
        if author:
            head.append('<p class="byline">by %s</p>' % esc(author))
        head.append(self.story_facts(cfg, story, prefix, words, len(chs)))
        if story.get("blurb"):
            head.append('<p class="blurb">%s</p>' % esc(story["blurb"]))
        if story.get("warnings"):
            head.append('<p class="warnings"><strong>Content notes:</strong> %s</p>' % esc(story["warnings"]))
        if story["kind"] == "chaptered" and chs:
            head.append('<p><a class="read-button" href="%s.html">Start reading</a></p>' % attr(chs[0]["slug"]))
        head.append("</div>\n</div>")

        parts = list(head)
        if story["kind"] == "single":
            if body:
                parts.append('<article class="prose opening">\n%s\n</article>' % body)
            if story["status"] == "complete" and body:
                parts.append('<p class="the-end">The end</p>')
        else:
            if body:
                parts.append('<div class="prose foreword">%s</div>' % body)
            if chs:
                lis = []
                for c in chs:
                    meta = []
                    if site.get("wordcount") and c.get("words"):
                        meta.append(nice_words(c["words"]))
                    meta.append(nice_date(c["date"]))
                    lis.append('<li><a href="%s.html"><span class="ch-title">%s</span><span class="ch-meta">%s</span></a></li>'
                               % (attr(c["slug"]), esc(c["title"]), esc(" \u00b7 ".join(meta))))
                parts.append('<section class="toc">\n<h2>Chapters</h2>\n<ol>\n%s\n</ol>\n</section>' % "\n".join(lis))
            else:
                parts.append('<p class="empty">No chapters published yet.</p>')

        desc = story.get("description") or story.get("blurb") or auto_summary(body)
        cls = self.body_classes(cfg, ["page-story", "story-" + story["slug"]])
        inner = '<div class="sheet">\n%s\n</div>' % "\n".join(parts)
        if story["kind"] == "chaptered" and lay.get("chapters") == "solo":
            main = '<main class="solo" id="read">\n%s\n</main>' % inner
        elif story["kind"] == "chaptered":
            main = ('<div class="reading">\n%s\n<main id="read">\n%s\n</main>\n</div>'
                    % (self.chapters_nav(cfg, story, prefix), inner))
        else:
            main = '<div class="plain" id="read">\n%s\n</div>' % inner
        if lay.get("backdrop"):
            img = '<img src="%s" alt="">' % attr(cover_src) if cover_src else ""
            main = '<div class="story-backdrop" aria-hidden="true">%s</div>\n%s' % (img, main)
        return self.doc(cfg, prefix=prefix, body_class=cls, title=story["title"], desc=desc,
                        rel="%s/index.html" % story["slug"], main_html=main, css=css, base=base,
                        og_type="article", image=story.get("cover", ""))

    def render_chapter(self, cfg, story, chapter, markdown, css=None, base=None):
        site = cfg["site"]
        prefix = "../"
        M = Markdown(prefix)
        body = M.render(strip_title_h1(markdown, chapter["title"]))
        chs = visible_chapters(story)
        slugs = [c["slug"] for c in chs]
        n = slugs.index(chapter["slug"]) + 1 if chapter["slug"] in slugs else 0
        meta = []
        if n:
            meta.append("Chapter %d of %d" % (n, len(chs)))
        if site.get("wordcount") and chapter.get("words"):
            meta.append(nice_words(chapter["words"]))
        if site.get("reading_time") and chapter.get("words"):
            meta.append(reading_time(chapter["words"], site.get("wpm", 240)))
        meta.append(nice_date(chapter["date"]))
        parts = [
            '<header class="chapter-head">\n<span class="in"><a href="index.html">%s</a></span>\n<h1>%s</h1>\n'
            '<p class="meta">%s</p>\n</header>' % (esc(story["title"]), esc(chapter["title"]), esc(" \u00b7 ".join(meta))),
            '<article class="prose opening">\n%s\n</article>' % body,
        ]
        if chapter.get("note"):
            parts.append('<aside class="note prose">\n<h2>Author\u2019s note</h2>\n%s\n</aside>'
                         % Markdown(prefix).render(chapter["note"]))
        if n and n == len(chs) and story["status"] == "complete":
            parts.append('<p class="the-end">The end</p>')
        lay = LAYOUTS[layout_of(cfg)]
        pager = []
        if n > 1:
            p = chs[n - 2]
            pager.append('<a class="prev" href="%s.html"><small>Previous</small>%s</a>' % (attr(p["slug"]), esc(p["title"])))
        if lay.get("pager_top"):
            pager.append('<a class="index" href="index.html"><small>Story</small>Contents</a>')
        if n and n < len(chs):
            x = chs[n]
            pager.append('<a class="next" href="%s.html"><small>Next</small>%s</a>' % (attr(x["slug"]), esc(x["title"])))
        if pager:
            parts.append('<nav class="pager" aria-label="Chapters">%s</nav>' % "".join(pager))
            if lay.get("pager_top"):
                parts.insert(0, '<nav class="pager top" aria-label="Chapters">%s</nav>' % "".join(pager))
        if lay.get("chapters") == "solo":
            drop = ""
            if lay.get("drop"):
                drop = ('<details class="contents-drop" data-drop><summary>Contents</summary>\n%s\n</details>\n'
                        % self.chapters_nav(cfg, story, prefix, chapter["slug"]))
            main = '<main class="solo" id="read">\n<div class="sheet">\n%s%s\n</div>\n</main>' % (drop, "\n".join(parts))
        else:
            main = ('<div class="reading">\n%s\n<main id="read">\n<div class="sheet">\n%s\n</div>\n</main>\n</div>'
                    % (self.chapters_nav(cfg, story, prefix, chapter["slug"]), "\n".join(parts)))
        desc = auto_summary(body) or story.get("blurb", "")
        cls = self.body_classes(cfg, ["page-chapter", "story-" + story["slug"], "chapter-" + chapter["slug"]])
        return self.doc(cfg, prefix=prefix, body_class=cls, title="%s | %s" % (chapter["title"], story["title"]),
                        desc=desc, rel="%s/%s.html" % (story["slug"], chapter["slug"]), main_html=main, css=css,
                        base=base, og_type="article", when=chapter["date"], image=story.get("cover", ""))

    def render_genre(self, cfg, name, stories, css=None, base=None):
        prefix = "../"
        cards = []
        for s in stories:
            src = self.cover_src(s, prefix)
            cover = ('<img class="cover" src="%s" alt="Cover of %s" loading="lazy">' % (attr(src), attr(s["title"]))
                     if src else '<span class="cover none">%s</span>' % esc(s["title"]))
            blurb = '<p>%s</p>' % esc(s["blurb"]) if s.get("blurb") else ""
            cards.append('<article class="book">\n<a href="%s../%s/index.html" tabindex="-1" aria-hidden="true">%s</a>\n<div>\n'
                         '<h2><a href="../%s/index.html">%s</a></h2>\n%s%s</div>\n</article>'
                         % ("", s["slug"], cover, s["slug"], esc(s["title"]), blurb,
                            self.story_facts(cfg, s, prefix, self.story_words(cfg, s), len(visible_chapters(s)))))
        main = ('<div class="plain" id="read">\n<h1 class="page-body">%s</h1>\n<div class="shelf">\n%s\n</div>\n'
                '<p><a href="%sindex.html">All stories</a></p>\n</div>'
                % (esc(name), "\n".join(cards), prefix))
        return self.doc(cfg, prefix=prefix, body_class=self.body_classes(cfg, ["page-genre", "genre-" + slugify(name)]),
                        title=name, desc="Stories tagged %s." % name, rel="genre/%s.html" % slugify(name),
                        main_html=main, css=css, base=base)

    # ---- RSS
    def rss_xml(self, cfg):
        site = cfg["site"]
        url = site["url"].rstrip("/")
        items = []
        for s, c in self.recent_chapters(cfg, 50):
            link = "%s/%s/%s.html" % (url, s["slug"], c["slug"])
            body = Markdown(url + "/").render(strip_title_h1(read_text(self.chapter_md(s["slug"], c["slug"])), c["title"]))
            when = email.utils.format_datetime(
                datetime.datetime.combine(datetime.date.fromisoformat(c["date"]), datetime.time(12, 0),
                                          tzinfo=datetime.timezone.utc))
            items.append(
                "<item>\n<title>%s</title>\n<link>%s</link>\n<guid isPermaLink=\"true\">%s</guid>\n"
                "<pubDate>%s</pubDate>\n<category>%s</category>\n<description>%s</description>\n"
                "<content:encoded><![CDATA[%s]]></content:encoded>\n</item>"
                % (_escape("%s: %s" % (s["title"], c["title"]), quote=False), _escape(link, quote=False),
                   _escape(link, quote=False), when, _escape(s["title"], quote=False),
                   _escape(auto_summary(body), quote=False), body.replace("]]>", "]]]]><![CDATA[>"))
            )
        return xml_ok(
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<rss version="2.0" xmlns:content="http://purl.org/rss/1.0/modules/content/" '
            'xmlns:atom="http://www.w3.org/2005/Atom">\n<channel>\n'
            "<title>%s</title>\n<link>%s/index.html</link>\n<description>%s</description>\n"
            '<language>%s</language>\n<generator>StoryGen</generator>\n'
            '<atom:link href="%s/rss" rel="self" type="application/rss+xml"/>\n%s\n</channel>\n</rss>\n'
            % (_escape(site["title"], quote=False), _escape(url, quote=False),
               _escape(site.get("description") or site.get("tagline") or site["title"], quote=False),
               _escape(site.get("lang") or "en", quote=False), _escape(url, quote=False), "\n".join(items))
        )

    def sitemap_xml(self):
        c = self.cfg
        url = c["site"]["url"].rstrip("/")
        rows = ["<url><loc>%s/index.html</loc></url>" % _escape(url, quote=False)]
        for p in c["pages"]:
            rows.append("<url><loc>%s</loc></url>" % _escape("%s/%s.html" % (url, p["slug"]), quote=False))
        for s in visible_stories(c):
            rows.append("<url><loc>%s</loc></url>" % _escape("%s/%s/index.html" % (url, s["slug"]), quote=False))
            for ch in visible_chapters(s):
                rows.append("<url><loc>%s</loc><lastmod>%s</lastmod></url>"
                            % (_escape("%s/%s/%s.html" % (url, s["slug"], ch["slug"]), quote=False), ch["date"]))
        for slug in genre_map(c):
            rows.append("<url><loc>%s</loc></url>" % _escape("%s/genre/%s.html" % (url, slug), quote=False))
        return ('<?xml version="1.0" encoding="UTF-8"?>\n<!-- generated by StoryGen -->\n'
                '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n%s\n</urlset>\n' % "\n".join(rows))

    def write_seo_files(self):
        site = self.cfg["site"]
        url = (site.get("url") or "").rstrip("/")
        sm, rb = self.root / "sitemap.xml", self.root / "robots.txt"

        def ours(path):
            return path.is_file() and "generated by StoryGen" in read_text(path)[:300]

        want = bool(site.get("sitemap")) and bool(url) and not site.get("noindex")
        if want and not sm.is_dir() and (not sm.exists() or ours(sm)):
            write_if_changed(sm, self.sitemap_xml())
        elif not want and ours(sm):
            sm.unlink()
        if url and site.get("noindex"):
            robots = "# generated by StoryGen\nUser-agent: *\nDisallow: /\n"
        elif want:
            robots = "# generated by StoryGen\nUser-agent: *\nAllow: /\nSitemap: %s/sitemap.xml\n" % url
        else:
            robots = None
        if robots and not rb.is_dir() and (not rb.exists() or ours(rb)):
            write_if_changed(rb, robots)
        elif robots is None and ours(rb):
            rb.unlink()

    # ---- build
    def write_layout_css(self):
        f = self.root / "layout.css"
        text = layout_css(layout_of(self.cfg), self.cfg)
        if not f.is_dir() and read_text(f) != text:
            write_text(f, text)
        tf = self.root / TEXT_FILE
        if text_active(self.cfg["site"].get("text")):
            tt = text_css(text + "\n" + read_text(self.css_path()), self.cfg["site"]["text"])
            if not tf.is_dir() and read_text(tf) != tt:
                write_text(tf, tt)
        elif tf.is_file() and read_text(tf).startswith(TEXT_MARK):
            tf.unlink()

    def build(self):
        c = self.cfg
        site = c["site"]
        self.write_layout_css()
        for s in c["stories"]:
            if s["kind"] == "single":
                s["words"] = count_words(read_text(self.story_md(s["slug"])))
            else:
                s.pop("words", None)
                for ch in s["chapters"]:
                    ch["words"] = count_words(read_text(self.chapter_md(s["slug"], ch["slug"])))
        files = {"index.html": self.render_library(c, read_text(self.home_md()))}
        for p in c["pages"]:
            files[p["slug"] + ".html"] = self.render_page(c, p, read_text(self.page_md(p["slug"])))
        for s in visible_stories(c):
            files["%s/index.html" % s["slug"]] = self.render_story(c, s, read_text(self.story_md(s["slug"])))
            for ch in visible_chapters(s):
                files["%s/%s.html" % (s["slug"], ch["slug"])] = self.render_chapter(
                    c, s, ch, read_text(self.chapter_md(s["slug"], ch["slug"])))
        for slug, g in genre_map(c).items():
            files["genre/%s.html" % slug] = self.render_genre(c, g["name"], g["stories"])
        if site.get("rss") and site.get("url"):
            xml = self.rss_xml(c)
            files["rss"] = xml
            files["rss.xml"] = xml
        for rel, text in files.items():
            write_if_changed(self.root / rel, text)
        for rel in set(c.get("generated", [])) - set(files):
            self.remove_generated(rel)
        c["generated"] = sorted(files)
        self.write_seo_files()
        self.save_cfg()

    def remove_generated(self, rel):
        """Delete a file this app generated earlier and no longer produces. Paths are checked so a
        tampered config can never reach outside the library folder or into the markdown sources."""
        try:
            p = (self.root / str(rel)).resolve()
            parts = p.relative_to(self.root.resolve()).parts
        except (ValueError, OSError):
            return
        if not parts or parts[0].startswith(".") or parts[0] == "assets":
            return
        if p.suffix not in (".html", ".xml") and p.name != "rss":
            return
        if p.is_file():
            p.unlink()
        parent = p.parent
        if parent != self.root.resolve():
            try:
                parent.rmdir()
            except OSError:
                pass

    # ---- css
    def add_css_stub(self, label, cls):
        css = read_text(self.css_path())
        if ("body.%s " % cls) not in css and ("body.%s{" % cls) not in css:
            write_text(self.css_path(), css.rstrip("\n") + "\n" + css_stub(label, cls))

    def get_css(self):
        return {"css": read_text(self.css_path())}

    def save_css(self, css):
        write_text(self.css_path(), str(css))
        self.write_layout_css()  # text.css follows the font sizes in style.css
        return {"ok": True}

    # ---- home and pages
    def get_home(self):
        return {"markdown": read_text(self.home_md())}

    def save_home(self, d):
        write_text(self.home_md(), str(d.get("markdown") or ""))
        self.build()
        return {"ok": True}

    def add_page(self, title):
        title = str(title or "").strip()[:120]
        if not title:
            raise ApiError("Give the page a title.")
        slug = self.unique_page_slug(title)
        self.cfg["pages"].append({"slug": slug, "title": title, "description": ""})
        write_text(self.page_md(slug), "")
        self.add_css_stub("Page: " + title, "page-" + slug)
        self.save_cfg()
        self.build()
        return {"slug": slug}

    def get_page(self, slug):
        p = self.find_page(slug)
        if not p:
            raise ApiError("That page does not exist.", 404)
        return {"page": p, "markdown": read_text(self.page_md(slug))}

    def save_page(self, slug, d):
        p = self.find_page(slug)
        if not p:
            raise ApiError("That page does not exist.", 404)
        p["title"] = str(d.get("title") or "").strip()[:120] or p["title"]
        p["description"] = str(d.get("description") or "").strip()[:320]
        wanted = slugify(str(d.get("new_slug") or "")) or p["slug"]
        if wanted != p["slug"]:
            new = self.unique_page_slug(wanted, exclude=p["slug"])
            if new != wanted:
                raise ApiError("Another page or story already uses the address %s." % wanted)
            rename_path(self.page_md(p["slug"]), self.page_md(new))
            p["slug"] = new
        write_text(self.page_md(p["slug"]), str(d.get("markdown") or ""))
        self.save_cfg()
        self.build()
        return {"slug": p["slug"]}

    def delete_page(self, slug):
        p = self.find_page(slug)
        if not p:
            raise ApiError("That page does not exist.", 404)
        self.cfg["pages"].remove(p)
        self.to_trash(self.page_md(slug))
        self.save_cfg()
        self.build()
        return {"ok": True}

    # ---- stories
    def add_story(self, title, kind="chaptered"):
        title = str(title or "").strip()[:160]
        if not title:
            raise ApiError("Give the story a title.")
        slug = self.unique_story_slug(title)
        story = {
            "slug": slug, "title": title, "subtitle": "", "author": "", "status": "ongoing",
            "kind": "single" if kind == "single" else "chaptered", "blurb": "", "cover": "", "genres": [],
            "warnings": "", "series": "", "series_no": "", "started": today(), "completed": "", "draft": False,
            "description": "", "chapters": [],
        }
        self.cfg["stories"].append(story)
        write_text(self.story_md(slug), "")
        self.add_css_stub("Story: " + title, "story-" + slug)
        self.save_cfg()
        self.build()
        return {"slug": slug}

    def get_story_api(self, slug):
        s = self.get_story(slug)
        return {"story": s, "markdown": read_text(self.story_md(slug))}

    def save_story(self, slug, d):
        s = self.get_story(slug)
        s["title"] = str(d.get("title") or "").strip()[:160] or s["title"]
        for k, limit in (("subtitle", 200), ("author", 120), ("blurb", 600), ("cover", 400),
                         ("warnings", 400), ("series", 120), ("series_no", 12), ("description", 320)):
            if k in d:
                s[k] = str(d.get(k) or "").strip()[:limit]
        if d.get("status") in STATUS_LABELS:
            s["status"] = d["status"]
        if d.get("kind") in ("single", "chaptered"):
            if d["kind"] == "single" and s["chapters"]:
                raise ApiError("This story has chapters, so it cannot become a single piece. "
                               "Delete the chapters first, or leave it as chaptered.")
            s["kind"] = d["kind"]
        if "genres" in d:
            known = {g for st in self.cfg["stories"] if st is not s for g in st.get("genres", [])}
            s["genres"] = clean_genres(d.get("genres"), known)
        if "draft" in d:
            s["draft"] = bool(d.get("draft"))
        if "started" in d:
            s["started"] = clean_date(d.get("started"))
        if "completed" in d:
            done = str(d.get("completed") or "").strip()
            s["completed"] = clean_date(done) if done else ""
        wanted = slugify(str(d.get("new_slug") or "")) or s["slug"]
        if wanted != s["slug"]:
            new = self.unique_story_slug(wanted, exclude=s["slug"])
            if new != wanted:
                raise ApiError("Another story or page already uses the address %s." % wanted)
            rename_path(self.story_dir(s["slug"]), self.story_dir(new))
            s["slug"] = new
        write_text(self.story_md(s["slug"]), str(d.get("markdown") or ""))
        self.save_cfg()
        self.build()
        return {"slug": s["slug"]}

    def delete_story(self, slug):
        s = self.get_story(slug)
        self.cfg["stories"].remove(s)
        self.to_trash(self.story_dir(slug))
        self.save_cfg()
        self.build()
        return {"ok": True}

    def move_story(self, slug, direction):
        stories = self.cfg["stories"]
        s = self.get_story(slug)
        i = stories.index(s)
        j = max(0, min(len(stories) - 1, i + (1 if int(direction) > 0 else -1)))
        stories.insert(j, stories.pop(i))
        self.save_cfg()
        self.build()
        return {"ok": True}

    def order_chapters(self, slug, order):
        s = self.get_story(slug)
        by = {c["slug"]: c for c in s["chapters"]}
        new = [by.pop(x) for x in (order if isinstance(order, list) else []) if x in by]
        s["chapters"] = new + list(by.values())
        self.save_cfg()
        self.build()
        return {"ok": True}

    # ---- chapters
    def get_chapter_api(self, sslug, cslug):
        s, c = self.get_chapter(sslug, cslug)
        return {"story": s["slug"], "chapter": c, "markdown": read_text(self.chapter_md(s["slug"], c["slug"]))}

    def save_chapter(self, d):
        title = str(d.get("title") or "").strip()[:160]
        if not title:
            raise ApiError("Give the chapter a title.")
        target = self.find_story(str(d.get("story") or ""))
        if not target:
            raise ApiError("Pick a story for this chapter.")
        if target["kind"] == "single":
            raise ApiError("%s is set up as a single piece. Change it to chaptered in the story editor first."
                           % target["title"])
        md = str(d.get("markdown") or "")
        wanted = slugify(str(d.get("new_slug") or "")) or slugify(title) or "chapter"
        orig_story, orig_slug = str(d.get("orig_story") or ""), str(d.get("orig_slug") or "")
        if orig_slug:
            ostory, ch = self.get_chapter(orig_story, orig_slug)
            old_path = self.chapter_md(ostory["slug"], ch["slug"])
            same = ostory is target
            if not same or wanted != ch["slug"]:
                new_slug = self.unique_chapter_slug(target, wanted, exclude=ch["slug"] if same else None)
                if not same:
                    ostory["chapters"].remove(ch)
                    target["chapters"].append(ch)
                ch["slug"] = new_slug
            new_path = self.chapter_md(target["slug"], ch["slug"])
            write_text(new_path, md)
            if old_path != new_path:
                old_path.unlink(missing_ok=True)
        else:
            ch = {"slug": self.unique_chapter_slug(target, wanted), "date": today(), "draft": False, "note": "", "words": 0}
            target["chapters"].append(ch)
            write_text(self.chapter_md(target["slug"], ch["slug"]), md)
        ch["title"] = title
        ch["note"] = str(d.get("note") or "")[:4000]
        ch["draft"] = bool(d.get("draft"))
        if d.get("date"):
            ch["date"] = clean_date(d.get("date"))
        ch["words"] = count_words(md)
        self.save_cfg()
        self.build()
        return {"story": target["slug"], "slug": ch["slug"], "chapter": ch}

    def delete_chapter(self, sslug, cslug):
        s, c = self.get_chapter(sslug, cslug)
        s["chapters"].remove(c)
        self.to_trash(self.chapter_md(s["slug"], c["slug"]))
        self.save_cfg()
        self.build()
        return {"ok": True}

    # ---- settings
    @staticmethod
    def clean_site(d, current):
        out = dict(current)
        for k, limit in (("title", 120), ("tagline", 200), ("footer", 400), ("author", 120), ("lang", 12),
                         ("description", 320)):
            if k in d:
                out[k] = str(d[k]).strip()[:limit]
        if "url" in d:
            out["url"] = str(d["url"]).strip().rstrip("/")[:300]
        if d.get("prose") in ("indented", "spaced"):
            out["prose"] = d["prose"]
        if d.get("layout") in LAYOUTS:
            out["layout"] = d["layout"]
        if "wpm" in d:
            try:
                out["wpm"] = max(60, min(1000, int(d["wpm"])))
            except (TypeError, ValueError):
                pass
        for k in SITE_BOOLS:
            if k in d:
                out[k] = bool(d[k])
        if isinstance(d.get("secure"), dict):
            out["secure"] = clean_portal(d["secure"], current.get("secure"))
        if isinstance(d.get("frame"), dict):
            out["frame"] = clean_frame(d["frame"], current.get("frame"))
        if isinstance(d.get("text"), dict):
            out["text"] = clean_text(d["text"], current.get("text"))
        if isinstance(d.get("brand"), dict):
            out["brand"] = clean_brand(d["brand"], current.get("brand"))
        out["title"] = out.get("title") or current.get("title") or "My stories"
        out["lang"] = out.get("lang") or "en"
        return out

    def save_settings(self, d):
        site = self.clean_site(d, self.cfg["site"])
        url = site.get("url", "")
        if url and not re.match(r"^https?://[^\s/]+", url):
            raise ApiError("The site URL must start with http:// or https://, for example https://stories.example.com")
        if site.get("rss") and not url:
            raise ApiError("Enter the site URL to turn on the feed. Feed readers need full web addresses.")
        if site.get("rss") and (self.root / "rss").is_dir():
            raise ApiError("A folder named rss already exists here. Rename or remove it to publish the feed.")
        if site.get("sitemap") and not url:
            raise ApiError("Enter the site URL to generate a sitemap. It needs full web addresses.")
        self.cfg["site"] = site
        self.save_cfg()
        self.build()
        return {"ok": True}

    def upload(self, name, data):
        stem, ext = os.path.splitext(os.path.basename(name))
        ext = ext.lower()
        if ext not in IMG_EXT:
            raise ApiError("Only image files can be added (png, jpg, gif, webp, svg, avif).")
        if not data:
            raise ApiError("That file is empty.")
        stem = re.sub(r"[^A-Za-z0-9_-]+", "-", stem).strip("-") or "image"
        folder = self.root / "assets"
        folder.mkdir(exist_ok=True)
        fn, n = stem + ext, 2
        while (folder / fn).exists():
            fn = "%s-%d%s" % (stem, n, ext)
            n += 1
        (folder / fn).write_bytes(data)
        return {"path": "assets/" + fn}

    # ---- preview
    def preview(self, p):
        cfg = copy.deepcopy(self.cfg)
        if isinstance(p.get("site"), dict):
            cfg["site"] = self.clean_site(p["site"], cfg["site"])
        if p.get("layout") in LAYOUTS:
            cfg["site"]["layout"] = p["layout"]
        css = p.get("css") if isinstance(p.get("css"), str) else read_text(self.css_path())
        view = p.get("view")
        md = str(p.get("markdown") or "")

        if view == "home":
            return {"html": self.render_library(cfg, md, css=css, base="/site/")}

        if view == "page":
            page = next((x for x in cfg["pages"] if x["slug"] == str(p.get("slug") or "")), None)
            if not page:
                raise ApiError("That page does not exist.", 404)
            page["title"] = str(p.get("title") or "").strip() or page["title"]
            page["description"] = str(p.get("description") or "").strip()
            return {"html": self.render_page(cfg, page, md, css=css, base="/site/")}

        if view == "story":
            s = self.find_story(str(p.get("slug") or ""), cfg)
            if not s:
                raise ApiError("That story does not exist.", 404)
            for k in ("title", "subtitle", "author", "blurb", "cover", "warnings", "series", "series_no"):
                if k in p:
                    s[k] = str(p.get(k) or "").strip()
            if p.get("status") in STATUS_LABELS:
                s["status"] = p["status"]
            if p.get("kind") in ("single", "chaptered"):
                s["kind"] = p["kind"] if not (p["kind"] == "single" and s["chapters"]) else s["kind"]
            if "genres" in p:
                s["genres"] = clean_genres(p.get("genres"))
            s["draft"] = False
            if s["kind"] == "single":
                s["words"] = count_words(md)
            return {"html": self.render_story(cfg, s, md, css=css, base="/site/%s/" % s["slug"]),
                    "words": count_words(md)}

        if view == "chapter":
            target = self.find_story(str(p.get("story") or ""), cfg)
            if not target:
                raise ApiError("Create a story first. Chapters live inside stories.", 409)
            ostory = self.find_story(str(p.get("orig_story") or ""), cfg)
            orig, pos = None, None
            if ostory:
                orig = next((c for c in ostory["chapters"] if c["slug"] == str(p.get("orig_slug") or "")), None)
                if orig:
                    pos = ostory["chapters"].index(orig) if ostory is target else None
                    ostory["chapters"].remove(orig)
            ch = dict(orig or {})
            ch.update(
                slug=slugify(str(p.get("new_slug") or "")) or slugify(str(p.get("title") or "")) or "chapter",
                title=str(p.get("title") or "").strip() or "Untitled chapter",
                note=str(p.get("note") or ""), draft=False,
                date=clean_date(p.get("date") or ch.get("date")), words=count_words(md),
            )
            if pos is None:
                target["chapters"].append(ch)
            else:
                target["chapters"].insert(pos, ch)
            if target["kind"] == "single":
                target["kind"] = "chaptered"
            return {"html": self.render_chapter(cfg, target, ch, md, css=css, base="/site/%s/" % target["slug"]),
                    "words": ch["words"]}

        # css and settings preview an existing page
        target = str(p.get("target") or "home")
        kind, _, rest = target.partition(":")
        if kind == "story":
            s = self.find_story(rest, cfg)
            if s:
                return {"html": self.render_story(cfg, s, read_text(self.story_md(s["slug"])), css=css,
                                                  base="/site/%s/" % s["slug"])}
        if kind == "chapter":
            sslug, _, cslug = rest.partition("/")
            s = self.find_story(sslug, cfg)
            ch = next((c for c in s["chapters"] if c["slug"] == cslug), None) if s else None
            if ch:
                return {"html": self.render_chapter(cfg, s, ch, read_text(self.chapter_md(sslug, cslug)), css=css,
                                                    base="/site/%s/" % sslug)}
        if kind == "page":
            page = next((x for x in cfg["pages"] if x["slug"] == rest), None)
            if page:
                return {"html": self.render_page(cfg, page, read_text(self.page_md(page["slug"])), css=css,
                                                 base="/site/")}
        return {"html": self.render_library(cfg, read_text(self.home_md()), css=css, base="/site/")}


# ----------------------------------------------------------------------------
# Publishing to a server
#
# Transfers use tools already on your machine (rsync, ssh, sftp, git) or Python's own
# ftplib. Nothing here implements SSH, so password logins for rsync and sftp need
# sshpass; key logins need nothing extra and are the better option.
#
# Security rules this code keeps:
#   * Settings are validated before any program runs. They live in config.json, which can
#     arrive with a site folder someone else made, so they are treated as untrusted.
#   * Secrets never appear on a command line or in the log. sshpass and git read them
#     from the environment, which only this user can read.
#   * Only regular files are published. Symlinks are skipped, so a link inside the site
#     folder cannot leak the file it points at.
#   * Files are copied to a private staging folder first, so saving in the editor during
#     a publish cannot change what is being sent halfway through.
#   * Deletions on the server only touch plain relative paths inside the target, and only
#     files an earlier publish sent there (rsync mirror mode excepted, which asks first).
# ----------------------------------------------------------------------------

DEPLOY_METHODS = ("rsync", "sftp", "ftp", "ftps", "git", "folder")
PASSWORD_ENV = APP.upper() + "_PASSWORD"
PUBLISH_DOTFILES = (".htaccess", ".well-known")
# base counts the log lines already dropped from the front, so a reader's position stays right.
JOB = {"running": False, "ok": None, "what": "", "lines": [], "base": 0, "started": "", "proc": None, "cancel": False}
JOB_LOCK = threading.Lock()

_CTRL = re.compile(r"[\x00-\x1f\x7f]")
_HOST_RE = re.compile(r"^(?:[A-Za-z0-9](?:[A-Za-z0-9-]{0,62})(?:\.[A-Za-z0-9-]{1,63})*\.?|\[[0-9A-Fa-f:.]+\]|[0-9A-Fa-f:.]+)$")
_USER_RE = re.compile(r"^[A-Za-z0-9_][A-Za-z0-9._-]{0,63}$")
_FTP_USER_RE = re.compile(r"^[A-Za-z0-9_][A-Za-z0-9._@+-]{0,127}$")
_BRANCH_RE = re.compile(r"^[A-Za-z0-9_][A-Za-z0-9._/-]{0,99}$")
_SHELL_META = set("$`;&|<>()*?[]{}'\"\\!#")
_DANGEROUS_ROOTS = {"", "/", "~", ".", "/bin", "/boot", "/dev", "/etc", "/home", "/lib", "/lib64", "/opt", "/proc",
                    "/root", "/run", "/sbin", "/srv", "/sys", "/tmp", "/usr", "/var", "/var/www", "/var/lib"}


def default_deploy():
    return {
        "method": "rsync",
        "host": "",
        "port": "",
        "user": "",
        "path": "",
        "key": "",
        "remote": "",
        "branch": "main",
        "mirror": False,
        "include_sources": False,
        "save_password": False,
        "passive": True,
        "insecure_tls": False,
        "full_upload": False,
    }


def clean_deploy(d, current):
    """Merge submitted settings over the stored ones. Shape only; validate_deploy checks meaning."""
    out = dict(default_deploy())
    if isinstance(current, dict):
        out.update({k: v for k, v in current.items() if k in out})
    if d.get("method") in DEPLOY_METHODS:
        out["method"] = d["method"]
    if out.get("method") not in DEPLOY_METHODS:
        out["method"] = "rsync"
    for k, limit in (("host", 253), ("user", 128), ("path", 400), ("key", 400), ("remote", 400), ("branch", 100)):
        if k in d:
            out[k] = str(d.get(k) or "").strip()[:limit]
        out[k] = str(out.get(k) or "")
    if "port" in d:
        out["port"] = str(d.get("port") or "").strip()[:5]
    out["port"] = str(out.get("port") or "")
    for k in ("mirror", "include_sources", "save_password", "passive", "insecure_tls", "full_upload"):
        if k in d:
            out[k] = bool(d[k])
        out[k] = bool(out.get(k))
    return out


def validate_deploy(dep, require=True):
    """Refuse anything that could be read as a command line option, a shell fragment, or a
    path outside the target. Raises ApiError with a message the user can act on.
    require=False allows blank fields, for saving settings that are not finished yet."""
    m = dep["method"]
    for k in ("host", "user", "path", "key", "remote", "branch", "port"):
        if _CTRL.search(dep.get(k) or ""):
            raise ApiError("The %s contains a control character, which is not allowed." % k)
    if dep.get("port"):
        if not dep["port"].isdigit() or not 1 <= int(dep["port"]) <= 65535:
            raise ApiError("The port must be a number from 1 to 65535, or blank for the default.")
    if m in ("rsync", "sftp", "ftp", "ftps"):
        if not dep.get("host") and require:
            raise ApiError("Fill in the Host.")
        if dep.get("host") and not _HOST_RE.match(dep["host"]):
            raise ApiError("The host must be a plain hostname or IP address, such as vps.example.com.")
        user = dep.get("user") or ""
        if m in ("ftp", "ftps"):
            if not user and require:
                raise ApiError("FTP needs a User.")
            if user and not _FTP_USER_RE.match(user):
                raise ApiError("The user name contains characters that are not allowed.")
        elif user and not _USER_RE.match(user):
            raise ApiError("The user name may only contain letters, digits, dot, dash and underscore.")
    if m in ("rsync", "sftp", "ftp", "ftps", "folder"):
        path = dep.get("path") or ""
        if not path and require:
            raise ApiError("Fill in the Path.")
        if path.startswith("-"):
            raise ApiError("The path cannot start with a dash.")
        if ".." in path.replace("\\", "/").split("/"):
            raise ApiError("The path cannot contain '..'. Use the full path instead.")
        if m != "folder" and (_SHELL_META & set(path) or " " in path):
            raise ApiError("The server path may only contain letters, digits, and . _ - / ~ @ + characters.")
    if m in ("rsync", "sftp", "git") and dep.get("key"):
        if dep["key"].startswith("-") or not Path(dep["key"]).expanduser().is_file():
            raise ApiError("The SSH key file %s does not exist." % dep["key"])
    if m == "git":
        remote = dep.get("remote") or ""
        if not remote and require:
            raise ApiError("Fill in the Git remote URL.")
        if remote.startswith("-"):
            raise ApiError("The git remote cannot start with a dash.")
        if re.match(r"^[A-Za-z][A-Za-z0-9+.-]*::", remote):
            raise ApiError("Git remote helpers of the form transport::address are not allowed here.")
        bits = urlsplit(remote)
        if bits.scheme and len(bits.scheme) > 1:
            if bits.scheme not in ("https", "http", "ssh", "git", "file"):
                raise ApiError("Use an https://, ssh:// or git@host:path remote.")
            if bits.password:
                raise ApiError("Do not put a password or token in the URL. Use the Password box instead.")
            if bits.hostname and bits.hostname.startswith("-"):
                raise ApiError("The host in the git remote cannot start with a dash.")
        branch = dep.get("branch") or "main"
        if not _BRANCH_RE.match(branch) or ".." in branch or branch.endswith((".lock", "/")):
            raise ApiError("The branch name is not valid.")
    return dep


def mirror_path_is_dangerous(path):
    p = path.strip().rstrip("/") or "/"
    if p in _DANGEROUS_ROOTS:
        return True
    return bool(re.match(r"^(/home/[^/]+|/Users/[^/]+|~[^/]*)$", p))


# ---- the job log

def job_say(line):
    with JOB_LOCK:
        JOB["lines"].append(str(line).rstrip("\r\n"))
        extra = len(JOB["lines"]) - 800
        if extra > 0:
            del JOB["lines"][:extra]
            JOB["base"] += extra


def job_status(since=0):
    try:
        since = max(0, int(since))
    except (TypeError, ValueError):
        since = 0
    with JOB_LOCK:
        return {"running": JOB["running"], "ok": JOB["ok"], "what": JOB["what"],
                "total": JOB["base"] + len(JOB["lines"]), "lines": JOB["lines"][max(0, since - JOB["base"]):]}


def job_cancelled():
    with JOB_LOCK:
        return JOB["cancel"]


def cancel_publish():
    with JOB_LOCK:
        if not JOB["running"]:
            return {"ok": False}
        JOB["cancel"] = True
        proc = JOB["proc"]
    job_say("Stopping at your request...")
    if proc is not None and proc.poll() is None:
        proc.terminate()
    return {"ok": True}


def run_stream(cmd, env=None, cwd=None):
    """Run a command with no terminal attached, sending its output to the job log."""
    job_say("$ " + " ".join(shlex.quote(c) for c in cmd))
    try:
        p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             env=env, cwd=cwd, text=True, bufsize=1, errors="replace")
    except FileNotFoundError:
        raise ApiError("%s is not installed on this machine." % cmd[0])
    with JOB_LOCK:
        JOB["proc"] = p
    try:
        for line in p.stdout:
            job_say(line)
        return p.wait()
    finally:
        p.stdout.close()
        with JOB_LOCK:
            JOB["proc"] = None
        if job_cancelled():
            raise ApiError("Stopped before it finished. The server may hold a partial upload; publish again to complete it.")


# ---- ssh helpers

def ssh_opts(dep, password):
    opts = ["-o", "StrictHostKeyChecking=accept-new", "-o", "ConnectTimeout=20",
            "-o", "ServerAliveInterval=15", "-o", "ServerAliveCountMax=4"]
    opts += ["-o", "BatchMode=no"] if password else ["-o", "BatchMode=yes"]
    if dep.get("key"):
        opts += ["-i", str(Path(dep["key"]).expanduser()), "-o", "IdentitiesOnly=yes"]
    if dep.get("port"):
        opts += ["-o", "Port=" + dep["port"]]
    return opts


def with_sshpass(cmd, password):
    """Put sshpass in front of a command. It reads the password from SSHPASS in the
    environment, which other users cannot read, instead of from the command line."""
    env = dict(os.environ)
    env.pop("SSHPASS", None)
    if not password:
        return cmd, env
    if not shutil.which("sshpass"):
        raise ApiError(
            "Password logins for this method need the sshpass program, which is not installed. "
            "Install it (openSUSE: sudo zypper install sshpass), or leave the password blank and use "
            "an SSH key, which is the safer option anyway."
        )
    env["SSHPASS"] = password
    return ["sshpass", "-e"] + cmd, env


def remote_target(dep):
    user = dep.get("user") or ""
    return ("%s@%s" % (user, dep["host"])) if user else dep["host"]


def server_path(dep):
    """Path on the server. For sftp and ftp a leading ~/ means the login folder, which is
    where relative paths start anyway."""
    p = dep["path"].strip()
    if dep["method"] in ("sftp", "ftp", "ftps"):
        if p in ("~", "~/"):
            return "."
        if p.startswith("~/"):
            return p[2:].rstrip("/") or "."
    return p.rstrip("/") or "/"


# ---- what gets published

def local_files(root):
    """Regular files to publish, relative to the site folder. Hidden files and folders are
    skipped (that covers the markdown sources and .git), except .htaccess and .well-known.
    Symlinks are skipped and reported, so a link cannot publish the file it points at."""
    out, skipped = [], []
    root = Path(root)
    for dirpath, dirnames, filenames in os.walk(root):
        here = Path(dirpath)
        keep = []
        for d in sorted(dirnames):
            full = here / d
            if full.is_symlink():
                skipped.append(full.relative_to(root).as_posix() + "/")
            elif not d.startswith(".") or d in PUBLISH_DOTFILES:
                keep.append(d)
        dirnames[:] = keep
        for f in sorted(filenames):
            full = here / f
            rel = full.relative_to(root).as_posix()
            if f.startswith(".") and f not in PUBLISH_DOTFILES:
                continue
            if full.is_symlink() or not full.is_file():
                skipped.append(rel)
                continue
            out.append(rel)
    return out, skipped


def safe_rel(rel):
    """True for a plain relative path with no way to climb out of the folder it is joined to."""
    if not isinstance(rel, str) or not rel or _CTRL.search(rel) or "\\" in rel:
        return False
    if rel.startswith("/") or re.match(r"^[A-Za-z]:", rel):
        return False
    return all(part not in ("", ".", "..") for part in rel.split("/"))


def stage(site, files):
    """Put the files in a private folder inside the sources folder and publish from there, so
    saving in the editor during an upload cannot change what is sent. Hard links cost no time
    or space, and they are a true snapshot because every writer here replaces a file with a new
    one instead of changing it in place. Across filesystems, or where links are not allowed, the
    file is copied. A file that disappeared since the folder was read is left out.
    Returns the folder and the files that made it in."""
    base = site.meta / "staging"
    base.mkdir(parents=True, exist_ok=True)
    for old in base.iterdir():
        # Left over from a crash, unless it is younger than a day: another copy of the tool, such as
        # a cron job next to the open editor, may be publishing from it right now.
        try:
            stale = old.is_dir() and not old.is_symlink() and time.time() - old.stat().st_mtime > 86400
        except OSError:
            continue
        if stale:
            shutil.rmtree(old, ignore_errors=True)
    tmp = Path(tempfile.mkdtemp(prefix="publish-", dir=str(base)))
    kept, copied = [], 0
    for rel in files:
        src = site.root / rel
        dst = tmp / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        try:
            if src.is_symlink():
                continue
            try:
                os.link(src, dst)
            except FileNotFoundError:
                raise
            except OSError:
                shutil.copy2(src, dst, follow_symlinks=False)
                copied += 1
        except FileNotFoundError:
            job_say("Skipped %s: it was removed while the publish was starting." % rel)
            continue
        kept.append(rel)
    if copied:
        job_say("Copied %d file(s) for the upload (hard links were not possible for them)." % copied)
    return tmp, kept


def target_key(dep):
    return "|".join([dep["method"], dep.get("host", ""), dep.get("port", ""), dep.get("user", ""),
                     dep.get("path", ""), dep.get("remote", "")])


def load_published(site, dep):
    """Files the last publish to this exact target sent, or None if there was none. Entries
    that are not plain relative paths are dropped, since the record lives in an editable file."""
    try:
        d = json.loads((site.meta / "published.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    if not isinstance(d, dict) or d.get("target") != target_key(dep):
        return None
    return [f for f in (d.get("files") or []) if safe_rel(f)]


def load_published_sigs(site, dep):
    """Size and modification time of every file the last publish to this exact target sent, or
    None when there is no such record, so the first publish anywhere sends everything."""
    try:
        d = json.loads((site.meta / "published.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    if not isinstance(d, dict) or d.get("target") != target_key(dep) or not isinstance(d.get("sigs"), dict):
        return None
    out = {}
    for k, v in d["sigs"].items():
        if safe_rel(k) and isinstance(v, list) and len(v) == 2 and all(isinstance(x, int) for x in v):
            out[k] = v
    return out


def file_sigs(root, files):
    out = {}
    for rel in files:
        try:
            st = (Path(root) / rel).stat()
        except OSError:
            continue
        out[rel] = [st.st_size, st.st_mtime_ns]
    return out


def changed_files(site, dep, files, sigs):
    """Files to send: every file when that was asked for or on the first publish to a target,
    otherwise those whose size or modification time differs from the last publish there."""
    if dep.get("full_upload"):
        return list(files)
    before = load_published_sigs(site, dep)
    if before is None:
        return list(files)
    return [f for f in files if before.get(f) != sigs.get(f)]


def save_published(site, dep, files, sigs=None):
    write_text(site.meta / "published.json",
               json.dumps({"target": target_key(dep), "files": sorted(files), "sigs": sigs or {},
                           "when": datetime.date.today().isoformat()}, indent=1))


# ---- saved password

def secret_path(site):
    return site.meta / "secret.json"


def secret_key(dep):
    """A saved password is tied to the method, host, port and user it was saved for, so
    pointing config.json somewhere else does not send it to a different server."""
    return "|".join([dep["method"], dep.get("host", ""), dep.get("port", ""), dep.get("user", ""),
                     dep.get("remote", "")])


def load_password(site, dep):
    try:
        d = json.loads(secret_path(site).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return ""
    if not isinstance(d, dict) or d.get("for") != secret_key(dep):
        return ""
    return str(d.get("password") or "")


def store_password(site, dep, password, keep):
    """Save or forget the password. A blank password never overwrites a saved one. The file
    is created with owner-only permissions, so it is never readable by others, even briefly."""
    p = secret_path(site)
    if not keep:
        if p.exists():
            p.unlink()
        return
    if not password:
        return
    data = json.dumps({"for": secret_key(dep), "password": password}).encode("utf-8")
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name(p.name + ".tmp")
    if tmp.exists():
        tmp.unlink()
    fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "wb") as fh:
        fh.write(data)
    os.replace(tmp, p)


def resolve_password(site, dep, given):
    """Password from the form, then the one saved for this target, then the environment."""
    if given:
        return given
    return load_password(site, dep) or os.environ.get(PASSWORD_ENV, "")


# ---- the methods

def rsync_commands(dep, password, staged, dry, last=(), exclude=()):
    """The rsync command lines for a publish: one run, or two when some files must go last.
    Run 1 excludes those files and the excluded folders, and rsync never deletes an excluded
    file on the receiver, so mirror mode leaves them alone. Run 2 sends only the held-back
    files and never deletes anything."""
    ssh = ["ssh"] + ssh_opts(dep, password)
    # -r -t -z without -l or -p: no symlinks, no local permission bits; --chmod gives sane web
    # permissions. The protect filter keeps server-side dotfiles (.htaccess, .well-known) safe
    # from --delete.
    base = ["rsync", "-rtz", "--human-readable", "--itemize-changes", "--timeout=120",
            "--chmod=D755,F644", "--filter=P .*"]
    if dry:
        base.append("--dry-run")
    tail = ["-e", " ".join(shlex.quote(x) for x in ssh), "--",
            str(staged) + "/", "%s:%s/" % (remote_target(dep), server_path(dep).rstrip("/"))]
    first = list(base)
    if dep.get("mirror"):
        first.append("--delete")
    first += ["--exclude=/" + f for f in last] + ["--exclude=/" + e.strip("/") + "/" for e in exclude]
    cmds = [first + tail]
    if last:
        inc = []
        for f in last:
            parts = f.split("/")
            for i in range(1, len(parts)):
                d = "--include=/" + "/".join(parts[:i]) + "/"
                if d not in inc:
                    inc.append(d)
            inc.append("--include=/" + f)
        cmds.append(base + inc + ["--exclude=*"] + tail)
    return cmds


def deploy_rsync(dep, password, staged, dry, last=(), exclude=()):
    if not shutil.which("rsync"):
        raise ApiError("rsync is not installed on this machine. Install it, or choose another method.")
    for i, cmd in enumerate(rsync_commands(dep, password, staged, dry, last, exclude)):
        if i:
            job_say("Now the files that go last: %s" % ", ".join(last))
        cmd, env = with_sshpass(cmd, password)
        code = run_stream(cmd, env=env)
        if code != 0:
            raise ApiError("rsync exited with code %d. The log above says why." % code)


def sftp_quote(s):
    """Quote an argument for an sftp batch file. Control characters are refused, so a name
    can never start a new batch command."""
    if _CTRL.search(s):
        raise ApiError("A file name contains a control character: %r" % s)
    return '"%s"' % s.replace("\\", "\\\\").replace('"', '\\"')


def deploy_sftp(site, dep, password, files, staged, dry, send=None):
    send = files if send is None else send
    if not shutil.which("sftp"):
        raise ApiError("The sftp program (part of OpenSSH) is not installed. Install it, or choose another method.")
    odd = [f for f in files if set(f) & set("*?[]\\\"")]
    if odd:
        raise ApiError("sftp treats * ? [ ] as wildcards, so these names cannot be uploaded safely with it: %s. "
                       "Rename them or use rsync." % ", ".join(odd[:5]))
    base = server_path(dep)
    previous = load_published(site, dep) or []
    stale = [f for f in previous if f not in files] if dep.get("mirror") else []
    lines, made = [], set()
    prefix = "/" if base.startswith("/") else ""
    walked = []
    for part in [p for p in base.split("/") if p and p != "."]:
        walked.append(part)
        lines.append("-mkdir " + sftp_quote(prefix + "/".join(walked)))
    for f in send:
        parts = f.split("/")[:-1]
        for i in range(len(parts)):
            sub = "/".join(parts[: i + 1])
            if sub not in made:
                made.add(sub)
                lines.append("-mkdir " + sftp_quote(base + "/" + sub))
    for f in send:
        lines.append("put %s %s" % (sftp_quote(str(staged / f)), sftp_quote(base + "/" + f)))
    for f in stale:
        lines.append("-rm " + sftp_quote(base + "/" + f))
    if dry:
        job_say("Dry run. %d file(s) would be uploaded and %d removed." % (len(send), len(stale)))
        for line in lines[:80]:
            job_say("  " + line)
        if len(lines) > 80:
            job_say("  ... and %d more" % (len(lines) - 80))
        return
    fd, batch = tempfile.mkstemp(prefix="%s-sftp-" % APP.lower(), suffix=".txt")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write("\n".join(lines) + "\n")
        cmd = ["sftp"] + ssh_opts(dep, password) + ["-b", batch, "--", remote_target(dep)]
        cmd, env = with_sshpass(cmd, password)
        code = run_stream(cmd, env=env)
    finally:
        os.unlink(batch)
    if code != 0:
        raise ApiError("sftp exited with code %d. The log above says why." % code)


def ftp_close(ftp):
    try:
        ftp.quit()
    except (OSError, EOFError, ftplib.Error):
        ftp.close()


def ftp_connect(dep, password):
    """Log in over FTP, or FTPS with the certificate checked unless that was switched off.
    FTP_TLS.login secures the control channel before the password is sent."""
    tls = dep["method"] == "ftps"
    if tls:
        ctx = ssl.create_default_context()
        if dep.get("insecure_tls"):
            ctx.check_hostname = False
            ctx.verify_mode = ssl.CERT_NONE
            job_say("The server certificate is not being checked, because you asked for that.")
        ftp = ftplib.FTP_TLS(context=ctx, timeout=30)
    else:
        job_say("WARNING: plain FTP sends your password and files unencrypted. Use FTPS or SFTP if you can.")
        ftp = ftplib.FTP(timeout=30)
    port = int(dep.get("port") or 21)
    job_say("Connecting to %s:%d" % (dep["host"], port))
    try:
        ftp.connect(dep["host"], port)
        ftp.login(dep.get("user") or "", password)
        if tls:
            ftp.prot_p()
    except ssl.SSLError as e:
        ftp.close()
        raise ApiError("The server's TLS certificate was refused (%s). Fix the certificate, tick "
                       "\"trust a self-signed certificate\", or use SFTP." % e)
    except ftplib.error_perm as e:
        ftp.close()
        raise ApiError("The server refused the login: %s" % e)
    except (OSError, EOFError) as e:
        ftp.close()
        raise ApiError("Could not connect: %s" % e)
    ftp.set_pasv(bool(dep.get("passive", True)))
    job_say("Logged in as %s" % dep.get("user"))
    return ftp


def ftp_enter(ftp, path, create):
    """Change into path one folder at a time, creating folders when asked. Returns the full path."""
    if path.startswith("/"):
        ftp.cwd("/")
    for part in [p for p in path.split("/") if p and p != "."]:
        try:
            ftp.cwd(part)
        except ftplib.error_perm:
            if not create:
                raise
            ftp.mkd(part)
            ftp.cwd(part)
    return ftp.pwd()


def deploy_ftp(site, dep, password, files, staged, dry, send=None):
    send = files if send is None else send
    if not password:
        raise ApiError("FTP needs a password.")
    previous = load_published(site, dep) or []
    stale = [f for f in previous if f not in files] if dep.get("mirror") else []
    if dry:
        job_say("Dry run. %d file(s) would be uploaded and %d removed." % (len(send), len(stale)))
        return
    ftp = ftp_connect(dep, password)
    try:
        home = ftp_enter(ftp, server_path(dep), create=True).rstrip("/")
        made = set()
        for i, f in enumerate(send, 1):
            if job_cancelled():
                raise ApiError("Stopped before it finished. Publish again to complete the upload.")
            parts = f.split("/")[:-1]
            for j in range(len(parts)):
                sub = "/".join(parts[: j + 1])
                if sub not in made:
                    made.add(sub)
                    try:
                        ftp.mkd(home + "/" + sub)
                    except ftplib.error_perm:
                        pass
            with open(staged / f, "rb") as fh:
                ftp.storbinary("STOR " + home + "/" + f, fh)
            if i % 10 == 0 or i == len(send):
                job_say("Uploaded %d/%d" % (i, len(send)))
        for f in stale:
            try:
                ftp.delete(home + "/" + f)
                job_say("Removed " + f)
            except ftplib.error_perm as e:
                job_say("Could not remove %s (%s)" % (f, e))
    finally:
        ftp_close(ftp)


def git_env(dep, password):
    """Environment for git: no prompts, ordinary transports only, and credentials supplied by
    a helper that reads them from the environment instead of the URL or the command line."""
    env = dict(os.environ)
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GIT_ALLOW_PROTOCOL"] = "https:http:ssh:git:file"
    ssh = ["ssh", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=accept-new", "-o", "ConnectTimeout=20"]
    if dep.get("key"):
        ssh += ["-i", str(Path(dep["key"]).expanduser()), "-o", "IdentitiesOnly=yes"]
    env["GIT_SSH_COMMAND"] = " ".join(shlex.quote(x) for x in ssh)
    env["PUBLISH_GIT_USER"] = dep.get("user") or "git"
    env["PUBLISH_GIT_PASS"] = password or ""
    return env


def git_cmd(*args):
    """git with this app's settings. The first empty credential.helper switches off any helper
    in your git config, so the token is neither read from nor saved into a credential store."""
    helper = ('!f() { test "$1" = get || return 0; echo "username=$PUBLISH_GIT_USER"; '
              'echo "password=$PUBLISH_GIT_PASS"; }; f')
    return ["git", "-c", "credential.helper=", "-c", "credential.helper=" + helper,
            "-c", "protocol.ext.allow=never", "-c", "http.lowSpeedLimit=1000", "-c", "http.lowSpeedTime=60"] + list(args)


GIT_MARK = "# Added by the Publish panel, since this folder is published somewhere else:"


def without_marked(text):
    """The lines of a .gitignore minus the folders an earlier publish left out under GIT_MARK."""
    out, skip = [], False
    for line in text.rstrip("\n").split("\n"):
        if skip or line == GIT_MARK:
            skip = line == GIT_MARK
            continue
        out.append(line)
    return out


def deploy_git(site, dep, password, dry, exclude=()):
    if not shutil.which("git"):
        raise ApiError("git is not installed on this machine.")
    branch = dep.get("branch") or "main"
    root = str(site.root)
    env = git_env(dep, password)
    who = (site.cfg.get("site") or {}).get("author") or APP
    for k, v in (("GIT_AUTHOR_NAME", who), ("GIT_COMMITTER_NAME", who),
                 ("GIT_AUTHOR_EMAIL", APP.lower() + "@localhost"), ("GIT_COMMITTER_EMAIL", APP.lower() + "@localhost")):
        env.setdefault(k, v)
    if not (site.root / ".git").exists():
        if run_stream(git_cmd("init", "-q", "-b", branch), cwd=root, env=env) != 0:
            raise ApiError("git init failed.")
    ignore = site.root / ".gitignore"
    current = read_text(ignore)
    lines = without_marked(current)
    if dep.get("include_sources"):
        lines = [x for x in lines if x.strip() != META_DIR + "/"]  # there from when they were left out
        wanted = [META_DIR + "/secret.json", META_DIR + "/secret.json.tmp", META_DIR + "/published.json",
                  META_DIR + "/media-secret.json", META_DIR + "/staging/", META_DIR + "/podcast/incoming/"]
    else:
        wanted = [META_DIR + "/"]
    lines += [w for w in wanted if w not in lines]
    for e in exclude:
        if "/" + e.strip("/") + "/" not in lines:
            lines += [GIT_MARK, "/" + e.strip("/") + "/"]
    text = "\n".join(lines).strip("\n") + "\n"
    if text != current:
        write_text(ignore, text)
    # Ignoring a file does not untrack one already committed, so take them out of the index. -f, since
    # an earlier dry run may have staged another version; with --cached the files on disk are not touched.
    private = [META_DIR + "/secret.json", META_DIR + "/media-secret.json"] if dep.get("include_sources") else [META_DIR]
    for e in private + [e.strip("/") for e in exclude]:
        run_stream(git_cmd("rm", "-r", "-f", "-q", "--cached", "--ignore-unmatch", "--", e), cwd=root, env=env)
    if run_stream(git_cmd("add", "-A"), cwd=root, env=env) != 0:
        raise ApiError("git add failed.")
    if dry:
        run_stream(git_cmd("status", "--short"), cwd=root, env=env)
        job_say("Dry run. Nothing was committed or pushed.")
        return
    if run_stream(git_cmd("diff", "--cached", "--quiet"), cwd=root, env=env) != 0:
        stamp = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
        if run_stream(git_cmd("commit", "-q", "-m", "Publish " + stamp), cwd=root, env=env) != 0:
            raise ApiError("git could not commit. The log above says why.")
    else:
        job_say("No changes to commit. Pushing the current commit anyway.")
    code = run_stream(git_cmd("push", "--", dep["remote"], "HEAD:refs/heads/" + branch), cwd=root, env=env)
    if code != 0:
        raise ApiError("git push exited with code %d. The log above says why." % code)


def folder_dest(site, dep):
    dest = Path(dep["path"]).expanduser().resolve()
    root = site.root.resolve()
    if dest == root or root in dest.parents or dest in root.parents:
        raise ApiError("The destination cannot be the site folder, inside it, or a folder that contains it.")
    return dest


def deploy_folder(site, dep, files, staged, dry, send=None):
    send = files if send is None else send
    dest = folder_dest(site, dep)
    previous = load_published(site, dep) or []
    stale = [f for f in previous if f not in files] if dep.get("mirror") else []
    if dry:
        job_say("Dry run. %d file(s) would be copied to %s and %d removed." % (len(send), dest, len(stale)))
        return
    dest.mkdir(parents=True, exist_ok=True)
    for i, f in enumerate(send, 1):
        if job_cancelled():
            raise ApiError("Stopped before it finished.")
        target = dest / f
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.is_symlink():
            target.unlink()
        shutil.copy2(staged / f, target, follow_symlinks=False)
        if i % 25 == 0 or i == len(send):
            job_say("Copied %d/%d" % (i, len(send)))
    for f in stale:
        p = dest / f
        try:
            inside = dest in p.resolve().parents
        except OSError:
            inside = False
        if inside and (p.is_file() or p.is_symlink()):
            p.unlink()
            job_say("Removed " + f)


def run_deploy(site, dep, password, dry):
    """Send the site. A site object may offer publish_plan(dep, dry), a dict with any of: last
    (files sent after everything else, such as a podcast feed that must not point at audio that
    is not up yet), exclude (folders left out and left alone on the server), before (run after
    staging, ahead of the transfer) and after (run once a real publish succeeded)."""
    method = dep["method"]
    plan_of = getattr(site, "publish_plan", None)
    plan = (plan_of(dep, dry) if plan_of else None) or {}
    exclude = tuple(plan.get("exclude") or ())
    if method == "git":
        if plan.get("before"):
            plan["before"]()
        deploy_git(site, dep, password, dry, exclude)
        if plan.get("after") and not dry:
            plan["after"]()
        return
    files, skipped = local_files(site.root)
    for s in skipped:
        job_say("Skipped %s (a symlink or special file, which is never published)" % s)
    if exclude:
        kept = [f for f in files if not f.startswith(exclude)]
        if len(kept) < len(files):
            job_say("%d file(s) under %s are left out here; they go to their own host." % (len(files) - len(kept),
                                                                                          ", ".join(exclude)))
        files = kept
    last = [f for f in (plan.get("last") or ()) if f in files]
    files = [f for f in files if f not in last] + last
    job_say("%d file(s) to publish from %s" % (len(files), site.root))
    staged, files = stage(site, files)
    try:
        if plan.get("before"):
            plan["before"]()
        sigs = file_sigs(staged, files)
        send = files
        if method in ("sftp", "ftp", "ftps", "folder"):
            send = changed_files(site, dep, files, sigs)
            if len(send) < len(files):
                job_say("%d of them changed since the last publish to this target; only those are sent. "
                        "Tick \"Upload every file\" to send them all." % len(send))
        if method == "rsync":
            deploy_rsync(dep, password, staged, dry, last, exclude)
        elif method == "sftp":
            deploy_sftp(site, dep, password, files, staged, dry, send)
        elif method in ("ftp", "ftps"):
            deploy_ftp(site, dep, password, files, staged, dry, send)
        elif method == "folder":
            deploy_folder(site, dep, files, staged, dry, send)
        else:
            raise ApiError("Unknown publish method.")
    finally:
        shutil.rmtree(staged, ignore_errors=True)
    if not dry:
        save_published(site, dep, files, sigs)
        if plan.get("after"):
            plan["after"]()


def remote_dir_test(path):
    """A shell test for a folder on the server. A leading ~/ stays outside the quotes, so the
    remote shell expands it to the login folder instead of looking for a folder named ~."""
    if path in ("~", "~/"):
        return 'test -d "$HOME"'
    if path.startswith("~/"):
        return 'test -d "$HOME"/' + shlex.quote(path[2:])
    return "test -d " + shlex.quote(path)


def test_deploy(site, dep, password):
    """A reachability check that changes nothing on the server."""
    method = dep["method"]
    if method in ("rsync", "sftp"):
        if not shutil.which("ssh"):
            raise ApiError("The ssh program is not installed, so the connection cannot be tested here.")
        path = server_path(dep)
        cmd = ["ssh"] + ssh_opts(dep, password) + [
            "--", remote_target(dep), remote_dir_test(path) + " && echo FOUND || echo MISSING"]
        cmd, env = with_sshpass(cmd, password)
        code = run_stream(cmd, env=env)
        if code != 0:
            raise ApiError("Could not log in (ssh exited %d). The log above says why." % code)
        job_say("Logged in. MISSING above means the path does not exist yet; the first publish creates it.")
    elif method in ("ftp", "ftps"):
        if not password:
            raise ApiError("FTP needs a password.")
        ftp = ftp_connect(dep, password)
        try:
            ftp_enter(ftp, server_path(dep), create=False)
            job_say("Path %s exists." % dep["path"])
        except ftplib.error_perm:
            job_say("Path %s does not exist yet. The first publish creates it." % dep["path"])
        finally:
            ftp_close(ftp)
    elif method == "git":
        if run_stream(git_cmd("ls-remote", "--heads", "--", dep["remote"]), env=git_env(dep, password)) != 0:
            raise ApiError("git could not reach that remote. The log above says why.")
        job_say("Remote reachable.")
    elif method == "folder":
        dest = Path(dep["path"]).expanduser()
        job_say("%s: %s" % (dest, "exists" if dest.is_dir() else "does not exist yet, it will be created"))
        parent = dest
        while not parent.is_dir() and parent != parent.parent:
            parent = parent.parent  # a publish creates every missing folder on the way
        if not os.access(str(parent), os.W_OK):
            raise ApiError("No permission to write to %s" % parent)
        job_say("Writable.")
    else:
        raise ApiError("Unknown publish method.")


def start_publish(site, d, dry=False, test=False):
    """Validate, build, then transfer on a background thread so the editor stays responsive."""
    d = d if isinstance(d, dict) else {}
    with JOB_LOCK:
        if JOB["running"]:
            raise ApiError("A publish is already running.")
    blocker = getattr(site, "publish_blocker", None)
    reason = blocker() if blocker else ""
    if reason:
        raise ApiError(reason)
    dep = validate_deploy(clean_deploy(d, site.cfg.get("deploy")))
    if dep["method"] == "folder":
        folder_dest(site, dep)
    if dep["method"] == "rsync" and dep.get("mirror") and not dry and not test:
        if mirror_path_is_dangerous(server_path(dep)):
            raise ApiError("Refusing to mirror into %s: removing files there could wipe far more than the "
                           "site. Point Path at the site's own folder." % dep["path"])
        if load_published(site, dep) is None and not d.get("confirm_mirror"):
            return {"needs_confirm": True, "message": (
                "This is the first publish to %s:%s with \"remove files\" turned on.\n\n"
                "Anything already in that folder on the server that is not part of this site will be "
                "deleted. Hidden files such as .htaccess and .well-known are kept.\n\n"
                "Run a dry run first if you are not sure. Continue?" % (dep["host"], dep["path"]))}
    site.cfg["deploy"] = dep
    site.save_cfg()
    given = str(d.get("password") or "")
    password = resolve_password(site, dep, given)
    if "save_password" in d:
        store_password(site, dep, given, dep.get("save_password"))
    if not test:
        site.build()
    # A site can hold the publish back when its own checks fail (the podcast feed check does).
    # A dry run still goes ahead, and "anyway" overrides it.
    check = getattr(site, "publish_check", None)
    problem = check() if (check and not test) else ""
    if problem and not dry and not d.get("anyway"):
        raise ApiError(problem)
    what = "Testing the connection" if test else ("Dry run" if dry else "Publishing")
    with JOB_LOCK:
        JOB.update(running=True, ok=None, what=what, lines=[], base=0, proc=None, cancel=False,
                   started=datetime.datetime.now().isoformat(" ", "seconds"))
    job_say("%s (%s) at %s" % (what, dep["method"], JOB["started"]))
    if problem:
        job_say("Warning: " + problem)

    def work():
        ok = False
        try:
            if test:
                test_deploy(site, dep, password)
            else:
                run_deploy(site, dep, password, dry)
            job_say("Done.")
            ok = True
        except ApiError as e:
            job_say("Stopped: %s" % e)
        except Exception as e:  # noqa: BLE001  (report anything unexpected instead of dying silently)
            job_say("Stopped: %s: %s" % (type(e).__name__, e))
            traceback.print_exc()
        with JOB_LOCK:
            JOB.update(running=False, ok=ok, proc=None)

    threading.Thread(target=work, daemon=True, name="publish").start()
    return {"started": True}


def deploy_info(site):
    dep = clean_deploy({}, site.cfg.get("deploy"))
    with JOB_LOCK:
        running = JOB["running"]
    return {
        "deploy": dep,
        "has_password": bool(load_password(site, dep)),
        "env_var": PASSWORD_ENV,
        "secret_path": str(secret_path(site)),
        "running": running,
        "tools": {t: bool(shutil.which(t)) for t in ("rsync", "ssh", "sftp", "sshpass", "git")},
    }


def save_deploy(site, d):
    d = d if isinstance(d, dict) else {}
    dep = validate_deploy(clean_deploy(d, site.cfg.get("deploy")), require=False)
    site.cfg["deploy"] = dep
    site.save_cfg()
    if "save_password" in d:
        store_password(site, dep, str(d.get("password") or ""), dep.get("save_password"))
    return {"ok": True, "has_password": bool(load_password(site, dep))}


# ----------------------------------------------------------------------------
# Opening libraries, remembering the last one
# ----------------------------------------------------------------------------

def remember_folder(path):
    try:
        write_text(CONFIG_HOME / "last.json", json.dumps({"folder": str(path)}))
    except OSError:
        pass


def last_folder():
    try:
        return json.loads((CONFIG_HOME / "last.json").read_text(encoding="utf-8")).get("folder")
    except (OSError, ValueError, AttributeError):
        return None


def open_site(path, confirm=False):
    path = str(path or "").strip()
    if not path:
        raise ApiError("Enter a folder path.")
    root = Path(path).expanduser().resolve()
    if root.exists() and not root.is_dir():
        raise ApiError("That path is a file, not a folder.")
    is_lib = (root / META_DIR / "config.json").exists()
    if not is_lib and root.exists() and not confirm:
        if any(not n.name.startswith(".") for n in root.iterdir()):
            return {
                "needs_confirm": True,
                "message": (
                    "This folder already has files that StoryGen did not create.\n\n"
                    "StoryGen will add its own files here and will overwrite index.html and any page "
                    "it generates with the same name. Existing style.css and images are kept.\n\n"
                    "Use this folder anyway?"
                ),
            }
    try:
        root.mkdir(parents=True, exist_ok=True)
    except OSError as e:
        raise ApiError("Could not create that folder: %s" % e)
    site = Library(root)
    site.load()
    CURRENT["site"] = site
    remember_folder(root)
    return {"state": site.state()}


def app_state():
    site = CURRENT["site"]
    if site is None:
        return {"folder": None, "suggest": str(Path.home() / "my-stories"), "last": last_folder()}
    return site.state()


def pick_folder():
    site = CURRENT["site"]
    start = str(site.root.parent) if site else str(Path.home())
    cmds = []
    if shutil.which("kdialog"):
        cmds.append(["kdialog", "--getexistingdirectory", start])
    if shutil.which("zenity"):
        cmds.append(["zenity", "--file-selection", "--directory", "--filename=" + start.rstrip("/") + "/"])
    if sys.platform == "darwin":
        cmds.append(["osascript", "-e", "POSIX path of (choose folder)"])
    cmds.append([sys.executable, "-c",
                 "import tkinter as t, tkinter.filedialog as f; r=t.Tk(); r.withdraw(); print(f.askdirectory())"])
    for cmd in cmds:
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
        except (OSError, subprocess.SubprocessError):
            continue
        if r.returncode == 0:
            return {"path": r.stdout.strip() or None, "available": True}
        if r.returncode == 1 and cmd[0] != sys.executable:
            return {"path": None, "available": True}
    return {"path": None, "available": False}


# ----------------------------------------------------------------------------
# HTTP layer
# ----------------------------------------------------------------------------

def api(method, route, query, h):
    q = parse_qs(query)
    parts = [unquote(x) for x in route.strip("/").split("/")]

    if parts == ["state"] and method == "GET":
        return app_state()
    if parts == ["open"] and method == "POST":
        d = h.read_json()
        return open_site(d.get("path", ""), bool(d.get("confirm")))

    w = CURRENT["site"]
    if w is None:
        raise ApiError("Open a library folder first.", 409)

    if parts == ["home"]:
        if method == "GET":
            return w.get_home()
        if method == "PUT":
            return w.save_home(h.read_json())
    if parts == ["pages"] and method == "POST":
        return w.add_page(h.read_json().get("title", ""))
    if len(parts) == 2 and parts[0] == "pages":
        if method == "GET":
            return w.get_page(parts[1])
        if method == "PUT":
            return w.save_page(parts[1], h.read_json())
        if method == "DELETE":
            return w.delete_page(parts[1])
    if parts == ["stories"] and method == "POST":
        d = h.read_json()
        return w.add_story(d.get("title", ""), d.get("kind", "chaptered"))
    if len(parts) == 2 and parts[0] == "stories":
        if method == "GET":
            return w.get_story_api(parts[1])
        if method == "PUT":
            return w.save_story(parts[1], h.read_json())
        if method == "DELETE":
            return w.delete_story(parts[1])
    if len(parts) == 3 and parts[0] == "stories" and method == "POST":
        if parts[2] == "move":
            return w.move_story(parts[1], h.read_json().get("dir", 1))
        if parts[2] == "order":
            return w.order_chapters(parts[1], h.read_json().get("chapters", []))
    if parts == ["chapters"] and method == "POST":
        return w.save_chapter(h.read_json())
    if len(parts) == 3 and parts[0] == "chapters":
        if method == "GET":
            return w.get_chapter_api(parts[1], parts[2])
        if method == "DELETE":
            return w.delete_chapter(parts[1], parts[2])
    if parts == ["css"]:
        if method == "GET":
            return w.get_css()
        if method == "PUT":
            return w.save_css(h.read_json().get("css", ""))
    if parts == ["settings"] and method == "PUT":
        return w.save_settings(h.read_json())
    if parts == ["preview"] and method == "POST":
        return w.preview(h.read_json())
    if parts == ["upload"] and method == "POST":
        return w.upload(q.get("name", ["image"])[0], h.read_body(MAX_UPLOAD))
    if parts == ["upload-font"] and method == "POST":
        return save_font_file(w.root, q.get("name", ["font"])[0], h.read_body(MAX_FONT + 1))
    if parts == ["rescan"] and method == "POST":
        return w.api_rescan()
    if parts == ["build"] and method == "POST":
        w.build()
        return {"ok": True}
    if parts == ["deploy"]:
        if method == "GET":
            return deploy_info(w)
        if method == "PUT":
            return save_deploy(w, h.read_json())
    if parts == ["publish"] and method == "POST":
        d = h.read_json()
        return start_publish(w, d, dry=bool(d.get("dry")), test=bool(d.get("test")))
    if parts == ["publish", "status"] and method == "GET":
        return job_status(q.get("since", ["0"])[0])
    if parts == ["publish", "cancel"] and method == "POST":
        return cancel_publish()
    raise ApiError("Unknown request.", 404)


class Handler(BaseHTTPRequestHandler):
    head_only = False
    server_version = APP

    def log_message(self, *args):
        pass

    # ---- helpers
    def read_body(self, limit):
        try:
            n = max(0, int(self.headers.get("Content-Length") or 0))
        except ValueError:
            raise ApiError("Bad Content-Length header.")
        if n > limit:
            raise ApiError("That file is too large.", 413)
        return self.rfile.read(n) if n else b""

    def read_json(self):
        raw = self.read_body(8 * 1024 * 1024)
        try:
            d = json.loads(raw.decode("utf-8")) if raw else {}
        except ValueError:
            raise ApiError("Bad request body.")
        if not isinstance(d, dict):
            raise ApiError("Bad request body.")
        return d

    def send_bytes(self, status, ctype, data, extra=None):
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        if not self.head_only:
            self.wfile.write(data)

    def send_file(self, path, ctype, extra=None):
        """Stream a file in chunks, answering a single byte range when one is asked for, so an
        audio or video file can be scrubbed in the preview without loading it into memory."""
        size = path.stat().st_size
        start, end, status = 0, size - 1, 200
        m = re.fullmatch(r"bytes=(\d*)-(\d*)", (self.headers.get("Range") or "").strip())
        if m and (m.group(1) or m.group(2)):
            if m.group(1):
                start = int(m.group(1))
                end = min(int(m.group(2)), size - 1) if m.group(2) else size - 1
            else:
                start, end = max(0, size - int(m.group(2))), size - 1
                if int(m.group(2)) == 0:
                    start = size
            if start >= size or start > end:
                self.send_response(416)
                self.send_header("Content-Range", "bytes */%d" % size)
                self.send_header("Content-Length", "0")
                self.end_headers()
                return
            status = 206
        length = max(0, end - start + 1)
        self.send_response(status)
        self.send_header("Content-Type", ctype)
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.send_header("Accept-Ranges", "bytes")
        if status == 206:
            self.send_header("Content-Range", "bytes %d-%d/%d" % (start, end, size))
        self.send_header("Content-Length", str(length))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        if self.head_only:
            return
        try:
            with open(path, "rb") as fh:
                fh.seek(start)
                left = length
                while left > 0:
                    chunk = fh.read(min(65536, left))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    left -= len(chunk)
        except (BrokenPipeError, ConnectionResetError):
            pass  # the browser stopped reading, which it does whenever a player seeks

    def send_json(self, obj, status=200):
        self.send_bytes(status, "application/json; charset=utf-8", json.dumps(obj).encode("utf-8"))

    def send_text(self, status, text):
        self.send_bytes(status, "text/plain; charset=utf-8", text.encode("utf-8"))

    def host_ok(self):
        port = SERVER["port"]
        return self.headers.get("Host", "") in ("127.0.0.1:%d" % port, "localhost:%d" % port)

    def send_site(self, rel):
        w = CURRENT["site"]
        if w is None:
            return self.send_text(404, "No library is open.")
        rel = unquote(rel)
        if "\x00" in rel:
            return self.send_text(404, "Not found")
        target = (w.root / rel).resolve()
        try:
            parts = target.relative_to(w.root).parts
        except ValueError:
            return self.send_text(403, "Forbidden")
        if any(p.startswith(".") for p in parts):
            return self.send_text(404, "Not found")
        if target.is_dir():
            target = target / "index.html"
        if not target.is_file():
            return self.send_text(404, "Not found. Save the page first so it gets generated.")
        ctype = mimetypes.guess_type(str(target))[0] or "application/octet-stream"
        if target.name == "rss":
            ctype = "application/rss+xml"
        if ctype.startswith("text/") or ctype.endswith("xml"):
            ctype += "; charset=utf-8"
        # Built pages share an origin with the editor, so scripts are refused outright. The generated
        # site has none, and this stops an uploaded SVG or pasted HTML from reaching the editor API.
        self.send_file(target, ctype, {
            "Content-Security-Policy": "script-src 'none'; object-src 'none'; base-uri 'self'",
            "X-Content-Type-Options": "nosniff",
        })

    # ---- routing
    def dispatch(self, method):
        try:
            parts = urlsplit(self.path)
            path = parts.path
            if not self.host_ok():
                return self.send_text(403, "Forbidden")
            if method == "GET" and path == "/":
                return self.send_bytes(200, "text/html; charset=utf-8", UI_HTML.replace("__TOKEN__", TOKEN).encode("utf-8"))
            if method == "GET" and path.startswith("/site/"):
                return self.send_site(path[len("/site/"):])
            if path.startswith("/api/"):
                if self.headers.get("X-Token") != TOKEN:
                    return self.send_json({"error": "Not authorized."}, 401)
                route = path[len("/api/"):]
                if route == "pick-folder" and method == "POST":
                    return self.send_json(pick_folder())
                if route == "quit" and method == "POST":
                    self.send_json({"ok": True})
                    threading.Thread(target=SERVER["httpd"].shutdown, daemon=True).start()
                    return
                with LOCK:
                    site = CURRENT["site"]
                    if site is not None and method != "GET" and route != "preview":
                        site.undo = copy.deepcopy(site.cfg)
                    try:
                        result = api(method, route, parts.query, self)
                    except ApiError:
                        # Refused halfway: forget what it had already set, unless it got as far as saving.
                        if site is not None and site.undo is not None:
                            site.cfg = site.undo
                        raise
                    finally:
                        if site is not None:
                            site.undo = None
                return self.send_json(result)
            return self.send_text(404, "Not found")
        except ApiError as e:
            self.send_json({"error": str(e)}, e.status)
        except Exception as e:  # noqa: BLE001
            traceback.print_exc()
            self.send_json({"error": "Unexpected error: %s" % e}, 500)

    def do_GET(self):
        self.dispatch("GET")

    def do_HEAD(self):
        """HEAD answers for the editor page and built files only; the API has nothing to offer it."""
        path = urlsplit(self.path).path
        if path != "/" and not path.startswith("/site/"):
            return self.send_text(405, "Method not allowed")
        self.head_only = True
        self.dispatch("GET")

    def do_POST(self):
        self.dispatch("POST")

    def do_PUT(self):
        self.dispatch("PUT")

    def do_DELETE(self):
        self.dispatch("DELETE")


# ----------------------------------------------------------------------------
# Editor UI (served to your browser; the editor uses JavaScript, generated sites do not)
# ----------------------------------------------------------------------------

UI_HTML = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>StoryGen</title>
<style>
:root {
  color-scheme: light;
  --ink: #241d18; --ink2: #342a22; --paper: #f1ede6; --panel: #ffffff; --panel2: #f8f5f0; --field: #ffffff;
  --line: #ddd5c8; --text: #24201b; --muted: #6b6459; --accent: #9a5b22;
  --primary: #9a5b22; --primary-d: #7d4917;
  --btn-bg: #ffffff; --btn-hover: #f8f5f0; --btn-line-hover: #bdb2a0;
  --side: #e8e2d8; --side-hover: #ded6c8; --side-active: #ffffff;
  --right: #ddd7cc; --right-bar: #f1ede6;
  --danger: #b3261e; --amber: #8a5a00; --amber-bg: #fff8e6; --amber-line: #e2c98f;
  --ok: #1c7a45;
}
:root[data-theme="dark"] {
  color-scheme: dark;
  --ink: #12100e; --ink2: #221d18; --paper: #16130f; --panel: #1d1a16; --panel2: #232019; --field: #14110e;
  --line: #352f27; --text: #e8e2d8; --muted: #a29a8c; --accent: #e0a86a;
  --primary: #a36a2f; --primary-d: #bb7c38;
  --btn-bg: #272219; --btn-hover: #312a20; --btn-line-hover: #574c3a;
  --side: #191612; --side-hover: #241f19; --side-active: #2a241c;
  --right: #100e0c; --right-bar: #17140f;
  --danger: #ff8a80; --amber: #f0c060; --amber-bg: #2b2412; --amber-line: #5a4a1e;
  --ok: #5fd69a;
}
* { box-sizing: border-box; }
[hidden] { display: none !important; }
html, body { height: 100%; margin: 0; }
body { font: 14px/1.45 system-ui, -apple-system, "Segoe UI", Roboto, sans-serif; color: var(--text); background: var(--paper); }
button, input, select, textarea { font: inherit; color: inherit; }
button { border: 1px solid var(--line); background: var(--btn-bg); padding: 5px 11px; border-radius: 6px; cursor: pointer; }
button:hover { border-color: var(--btn-line-hover); background: var(--btn-hover); }
button:disabled { opacity: 0.45; cursor: default; }
button.primary { background: var(--primary); border-color: var(--primary); color: #fff; }
button.primary:hover { background: var(--primary-d); border-color: var(--primary-d); }
button.danger { color: var(--danger); }
input[type=text], input[type=date], input[type=number], input:not([type]), input[type=url], select, textarea.small {
  border: 1px solid var(--line); border-radius: 6px; padding: 5px 8px; background: var(--field); min-width: 0;
}
:focus-visible { outline: 2px solid var(--accent); outline-offset: 1px; }
.grow { flex: 1; }
.hint { color: var(--muted); font-size: 12px; }

#workspace { display: flex; flex-direction: column; height: 100vh; }
#top { background: var(--ink); border-bottom: 1px solid var(--ink2); color: #fff; display: flex; flex-wrap: wrap; align-items: center; gap: 6px; padding: 8px 12px; }
#top button { padding: 4px 9px; background: transparent; border-color: #4a3f33; color: #f0e9df; }
#top button:hover { background: var(--ink2); border-color: #6b5b49; }
#top .brand { font-weight: 700; margin-right: 6px; }
#top .sep { width: 1px; height: 22px; background: #4a3f33; margin: 0 6px; }
#folder { color: #a89b8b; font: 12px ui-monospace, Consolas, monospace; max-width: 160px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
#dirty { color: #ffd479; font-size: 12px; }

#main { flex: 1; min-height: 0; display: grid; grid-template-columns: 250px minmax(0, 1fr) minmax(0, 1fr); }
#side { background: var(--side); border-right: 1px solid var(--line); overflow: auto; padding: 8px; }
#side h3 { font-size: 12px; font-weight: 600; color: var(--muted); margin: 14px 6px 4px; }
.item { display: flex; justify-content: space-between; align-items: center; gap: 6px; width: 100%; text-align: left; border: 0; background: transparent; padding: 5px 8px; border-radius: 6px; }
.item:hover { background: var(--side-hover); }
.item.active { background: var(--side-active); box-shadow: inset 3px 0 0 var(--accent); }
.item .t { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.item.story { font-weight: 600; margin-top: 6px; }
.item.chapter { padding-left: 22px; }
.item.add { padding-left: 22px; color: var(--muted); font-size: 12px; }
.chip { font-size: 11px; padding: 1px 7px; border-radius: 99px; border: 1px solid var(--line); white-space: nowrap; color: var(--muted); }
.chip.draft { color: var(--amber); border-color: var(--amber-line); background: var(--amber-bg); }
.empty { color: var(--muted); padding: 4px 8px; font-size: 13px; }

#left { display: flex; flex-direction: column; min-width: 0; min-height: 0; background: var(--panel); border-right: 1px solid var(--line); overflow: auto; }
#left .fill { display: flex; flex-direction: column; flex: 1; min-height: 0; }
.bar { display: flex; flex-wrap: wrap; align-items: center; gap: 8px; padding: 8px 10px; border-bottom: 1px solid var(--line); }
.bar.sub { background: var(--panel2); }
.bar label { display: inline-flex; align-items: center; gap: 6px; }
.bar label.wide { flex: 1; min-width: 220px; }
.bar label.wide input { flex: 1; }
.title-input { flex: 1; min-width: 140px; font-size: 16px; font-weight: 600; border: 1px solid transparent !important; padding: 5px 8px; }
.title-input:hover, .title-input:focus { border-color: var(--line) !important; }
.md-tools { display: flex; flex-wrap: wrap; gap: 4px; padding: 6px 10px; border-bottom: 1px solid var(--line); }
.md-tools button { padding: 2px 8px; font-size: 13px; }
.code { flex: 1; width: 100%; min-height: 240px; border: 0; resize: none; padding: 14px 16px; background: var(--panel); color: var(--text);
  font: 15px/1.6 ui-monospace, "SF Mono", Consolas, "DejaVu Sans Mono", monospace; tab-size: 2; }
.slug-wrap { display: inline-flex; align-items: center; gap: 2px; color: var(--muted); }
.slug-wrap input { width: 165px; }
.pad { padding: 14px; display: flex; flex-direction: column; gap: 12px; max-width: 620px; }
.field { display: flex; flex-direction: column; gap: 4px; }
.field input, .field select, .field textarea { width: 100%; }
.field textarea, textarea.small { border: 1px solid var(--line); border-radius: 6px; padding: 6px 8px; background: var(--field); resize: vertical; font: inherit; }
.two { display: flex; gap: 10px; flex-wrap: wrap; }
.two > * { flex: 1 1 12rem; }
fieldset { border: 1px solid var(--line); border-radius: 8px; padding: 10px 12px; display: flex; flex-direction: column; gap: 8px; }
legend { font-weight: 600; padding: 0 4px; }
details.box { border-bottom: 1px solid var(--line); }
details.box > summary { cursor: pointer; padding: 8px 10px; font-weight: 600; background: var(--panel2); list-style: none; }
details.box > summary::-webkit-details-marker { display: none; }
details.box > summary::before { content: "\25B8 "; color: var(--muted); }
details.box[open] > summary::before { content: "\25BE "; }
details.box .pad { max-width: none; }
.ch-row { display: flex; align-items: center; gap: 6px; padding: 5px 10px; border-top: 1px solid var(--line); }
.ch-row .t { flex: 1; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.ch-row .n { color: var(--muted); font-variant-numeric: tabular-nums; min-width: 1.5em; text-align: right; }
.ch-row button { padding: 1px 8px; }
.words { color: var(--muted); font-size: 12px; font-variant-numeric: tabular-nums; }

#right { display: flex; flex-direction: column; min-width: 0; min-height: 0; background: var(--right); }
#right .bar { background: var(--right-bar); }
#right a { color: var(--accent); }
#pv-wrap { flex: 1; position: relative; overflow: hidden; }
#preview { position: absolute; top: 0; left: 0; border: 0; background: #fff; transform-origin: 0 0; }
#pv-size button { padding: 2px 8px; font-size: 12px; }
#pv-size button.on { background: var(--primary); border-color: var(--primary); color: #fff; }
#toast { position: fixed; bottom: 18px; left: 50%; transform: translateX(-50%); background: var(--ink); color: #fff; padding: 8px 16px; border-radius: 8px; opacity: 0; pointer-events: none; transition: opacity 0.15s; max-width: 80vw; }
#toast.show { opacity: 1; }
#toast.bad { background: #b3261e; }

.log { flex: 1; min-height: 160px; margin: 0; padding: 10px 12px; overflow: auto; white-space: pre-wrap;
  background: var(--field); border-top: 1px solid var(--line); font: 12px/1.5 ui-monospace, Consolas, monospace; }
.log .bad { color: var(--danger); }
.dot { display: inline-block; width: 8px; height: 8px; border-radius: 50%; background: var(--muted); margin-right: 5px; }
.dot.on { background: var(--ok, #1c7a45); }
.tools { display: flex; flex-wrap: wrap; gap: 4px 14px; }
#welcome { max-width: 540px; margin: 12vh auto; background: var(--panel); border: 1px solid var(--line); border-radius: 10px; padding: 28px; }
#welcome h1 { margin: 0 0 6px; font-size: 22px; }
#welcome p { color: var(--muted); margin: 0 0 18px; }
#welcome .row { display: flex; gap: 8px; margin-bottom: 12px; }
#welcome .row input { flex: 1; }
</style>
<script>
(function () {
  var t = null;
  try { t = localStorage.getItem("storygen-theme"); } catch (e) { t = null; }
  if (t !== "dark" && t !== "light") t = (window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches) ? "dark" : "light";
  document.documentElement.setAttribute("data-theme", t);
})();
</script>
</head>
<body>

<div id="welcome" hidden>
  <h1>StoryGen</h1>
  <p>Choose the folder where your stories live. If the folder is new or empty, a fresh library is created there. If it holds a StoryGen library, it opens as you left it.</p>
  <div class="row">
    <input id="w-path" aria-label="Library folder path" placeholder="/home/you/my-stories">
    <button id="w-browse">Browse</button>
  </div>
  <button id="w-open" class="primary">Open library</button>
</div>

<div id="workspace" hidden>
  <div id="top">
    <span class="brand">StoryGen</span>
    <button data-act="new-story">New story</button>
    <button data-act="new-chapter">New chapter</button>
    <button data-act="home">Library page</button>
    <button data-act="new-page">Add page</button>
    <span class="sep"></span>
    <button data-act="css">Layout and CSS</button>
    <button data-act="settings">Settings</button>
    <button data-act="rescan" title="Pick up .md files and folders added under .storygen/stories">Rescan files</button>
    <span class="grow"></span>
    <span id="dirty" hidden>Unsaved changes</span>
    <span id="folder" title=""></span>
    <button data-act="theme" id="b-theme">Dark mode</button>
    <button data-act="publish">Publish</button>
    <button data-act="switch">Switch folder</button>
    <button data-act="quit">Quit</button>
  </div>
  <div id="main">
    <aside id="side" aria-label="Stories and chapters"></aside>
    <section id="left" aria-label="Editor"></section>
    <section id="right" aria-label="Preview">
      <div class="bar"><span class="hint">Live preview</span><span id="pv-size" role="group" aria-label="Preview width"><button data-pv="desktop">Desktop</button> <button data-pv="mobile">Mobile</button> <button data-pv="fit">Fit</button></span><span class="grow"></span><a id="open-built" href="/site/index.html" target="_blank" rel="noopener">Open built site in a tab</a></div>
      <div id="pv-wrap"><iframe id="preview" title="Site preview" sandbox="allow-same-origin allow-popups allow-popups-to-escape-sandbox"></iframe></div>
    </section>
  </div>
</div>
<div id="toast" role="status"></div>

<script>
const TOKEN = "__TOKEN__";
const $ = (s, r) => (r || document).querySelector(s);
const $$ = (s, r) => Array.from((r || document).querySelectorAll(s));

let S = null;
let view = { type: "none" };
let dirty = false;
let timer = null;
let slugTouched = false;

const MD_TOOLS = `
<div class="md-tools">
  <button data-md="italic" title="Italic"><i>I</i></button>
  <button data-md="bold" title="Bold"><b>B</b></button>
  <button data-md="break" title="Scene break">Scene break</button>
  <button data-md="heading">Heading</button>
  <button data-md="quote" title="Epigraph or quoted passage">Quote</button>
  <button data-md="link">Link</button>
  <button data-md="image" title="Upload an image and insert it at the cursor. You can also paste or drag images into the text.">Upload image</button>
  <span class="grow"></span>
  <span class="words" id="wc"></span>
  <input type="file" id="img-file" accept="image/*" hidden>
</div>`;

const HOME_TPL = `
<div class="fill">
  <div class="bar"><strong>Library page</strong><span class="hint">Your stories are listed below this text.</span><span class="grow"></span><button id="h-save" class="primary">Save</button></div>
  MDTOOLS
  <textarea id="md" class="code" spellcheck="true" placeholder="A short introduction, or leave it empty"></textarea>
</div>`;

const PAGE_TPL = `
<div class="fill">
  <div class="bar">
    <input id="g-title" class="title-input" placeholder="Page title" aria-label="Page title">
    <button id="g-save" class="primary">Save</button>
  </div>
  <div class="bar sub">
    <label>Address <span class="slug-wrap"><input id="g-slug" aria-label="Page address">.html</span></label>
    <span class="grow"></span>
    <button id="g-delete" class="danger">Delete page</button>
  </div>
  <div class="bar sub"><label class="wide">Description <input id="g-desc" maxlength="320" placeholder="Optional, used by search engines"></label></div>
  MDTOOLS
  <textarea id="md" class="code" spellcheck="true" placeholder="Write the page in Markdown"></textarea>
</div>`;

const STORY_TPL = `
<div class="fill">
  <div class="bar">
    <input id="s-title" class="title-input" placeholder="Story title" aria-label="Story title">
    <label title="Drafts are saved but left out of the built site"><input type="checkbox" id="s-draft"> Draft</label>
    <button id="s-save" class="primary">Save</button>
  </div>
  <div class="bar sub">
    <label>Address <span class="slug-wrap"><input id="s-slug" aria-label="Story address">/</span></label>
    <label>Status <select id="s-status"></select></label>
    <label>Form <select id="s-kind"><option value="chaptered">Chapters</option><option value="single">Single piece</option></select></label>
    <span class="grow"></span>
    <button id="s-up">Move up</button>
    <button id="s-down">Move down</button>
    <button id="s-delete" class="danger">Delete</button>
  </div>
  <details class="box" id="s-details">
    <summary>Story details: blurb, cover, genres, author, series, dates</summary>
    <div class="pad">
      <div class="two">
        <label class="field">Subtitle <input id="s-subtitle" placeholder="Optional"></label>
        <label class="field">Author <input id="s-author" placeholder="Defaults to the name in Settings"></label>
      </div>
      <label class="field">Blurb <textarea id="s-blurb" rows="3" maxlength="600" placeholder="The pitch, shown on the library page and the story page"></textarea></label>
      <div class="two">
        <label class="field">Cover image <span style="display:flex;gap:6px"><input id="s-cover" placeholder="assets/cover.jpg"><button id="s-cover-pick" type="button">Upload</button></span></label>
        <label class="field">Genres <input id="s-genres" placeholder="Horror, Novelette (separate with commas)"></label>
      </div>
      <label class="field">Content notes <input id="s-warnings" maxlength="400" placeholder="Optional, shown under the blurb"></label>
      <div class="two">
        <label class="field">Series <input id="s-series" placeholder="Optional"></label>
        <label class="field">Number in series <input id="s-series_no" placeholder="2"></label>
      </div>
      <div class="two">
        <label class="field">Started <input type="date" id="s-started"></label>
        <label class="field">Completed <input type="date" id="s-completed"></label>
      </div>
      <label class="field">Meta description <input id="s-description" maxlength="320" placeholder="Defaults to the blurb"></label>
      <input type="file" id="cover-file" accept="image/*" hidden>
    </div>
  </details>
  <details class="box" open id="s-chapbox">
    <summary>Chapters, in reading order</summary>
    <div id="s-chapters"></div>
    <div class="bar"><button id="s-new">New chapter</button><span class="hint" id="s-total"></span></div>
  </details>
  <div class="bar sub"><span class="hint" id="s-md-hint"></span></div>
  MDTOOLS
  <textarea id="md" class="code" spellcheck="true"></textarea>
</div>`;

const CHAP_TPL = `
<div class="fill">
  <div class="bar">
    <input id="c-title" class="title-input" placeholder="Chapter title" aria-label="Chapter title">
    <label title="Drafts are saved but left out of the built site"><input type="checkbox" id="c-draft"> Draft</label>
    <button id="c-save" class="primary">Save</button>
  </div>
  <div class="bar sub">
    <label>Story <select id="c-story" aria-label="Story"></select></label>
    <label>Date <input type="date" id="c-date"></label>
    <label>Address <span class="slug-wrap"><span id="c-storyslug"></span>/<input id="c-slug" aria-label="Chapter address">.html</span></label>
    <span class="grow"></span>
    <button id="c-import" title="Load a Markdown or text file from your computer">Import file</button>
    <input type="file" id="c-file" accept=".md,.markdown,.txt,text/markdown,text/plain" hidden>
    <button id="c-up">Move up</button>
    <button id="c-down">Move down</button>
    <button id="c-delete" class="danger">Delete</button>
  </div>
  <details class="box" id="c-notebox">
    <summary>Author's note, shown after the chapter</summary>
    <div class="pad"><textarea id="c-note" class="small" rows="3" placeholder="Optional. Markdown works here too."></textarea></div>
  </details>
  MDTOOLS
  <textarea id="md" class="code" spellcheck="true" placeholder="Write the chapter here. A blank line starts a new paragraph, and *** makes a scene break."></textarea>
</div>`;

const CSS_TPL = `
<div class="fill">
  <div class="bar">
    <label>Layout <select id="layout"></select></label>
    <button id="apply-layout">Use this layout</button>
    <span class="hint" id="layout-desc"></span>
  </div>
  <div class="bar">
    <label>Theme <select id="theme"></select></label>
    <button id="apply-theme">Apply theme</button>
    <span class="grow"></span>
    <button id="css-save" class="primary">Save CSS</button>
  </div>
  <div class="bar sub">
    <label>Preview <select id="css-target"></select></label>
    <span class="grow"></span>
    <button id="jump-global">Go to theme</button>
    <button id="jump-pages">Go to page specific</button>
  </div>
  <textarea id="css" class="code" spellcheck="false" wrap="off"></textarea>
</div>`;

const SET_TPL = `
<div class="fill">
  <div class="bar"><strong>Settings</strong><span class="grow"></span><button id="st-save" class="primary">Save settings</button></div>
  <div class="pad">
    <label class="field">Site title <input id="st-title"></label>
    <label class="field">Tagline <input id="st-tagline" placeholder="Shown next to the title"></label>
    <label class="field">Author name <input id="st-author" placeholder="Used for bylines and {author} in the footer"></label>
    <label class="field">Meta description <textarea id="st-description" rows="2" maxlength="320" placeholder="Used for the library page in search engines"></textarea></label>
    <label class="field">Footer text <input id="st-footer"><span class="hint">You can use {year}, {title} and {author}. Inline markdown works.</span></label>
    <label class="field">Language code <input id="st-lang" placeholder="en" style="max-width:100px"></label>
    <label class="field">Site URL <input id="st-url" placeholder="https://stories.example.com"><span class="hint">Needed for the feed, canonical links and the sitemap.</span></label>
    <fieldset>
      <legend>Reading</legend>
      <label><input type="radio" name="st-prose" value="indented"> Indented paragraphs, like a printed book</label>
      <label><input type="radio" name="st-prose" value="spaced"> Spaced paragraphs, like a web page</label>
      <label><input type="checkbox" id="st-dropcap"> Drop capital on the first paragraph</label>
      <label><input type="checkbox" id="st-wordcount"> Show word counts</label>
      <label><input type="checkbox" id="st-reading_time"> Show estimated reading time</label>
      <label class="field">Reading speed <input type="number" id="st-wpm" min="60" max="1000" step="10" style="max-width:120px"><span class="hint">Words per minute used for that estimate. 240 is typical for fiction.</span></label>
      <label><input type="checkbox" id="st-updates"> List the latest chapters on the library page</label>
    </fieldset>
    <fieldset>
      <legend>Feed and search engines</legend>
      <label><input type="checkbox" id="st-rss"> Publish a feed of new chapters at <b id="st-rss-addr"></b></label>
      <label><input type="checkbox" id="st-sitemap"> Generate sitemap.xml and robots.txt</label>
      <label><input type="checkbox" id="st-noindex"> Ask search engines not to index this site</label>
    </fieldset>
    PORTALBOX
  </div>
</div>`;

async function api(method, path, body) {
  const opt = { method, headers: { "X-Token": TOKEN } };
  if (body !== undefined) { opt.headers["Content-Type"] = "application/json"; opt.body = JSON.stringify(body); }
  const r = await fetch("/api/" + path, opt);
  let data = {};
  try { data = await r.json(); } catch (e) { data = { error: "Unexpected response from the server." }; }
  if (!r.ok) throw new Error(data.error || r.statusText);
  return data;
}

function toast(msg, kind) {
  const t = $("#toast");
  t.textContent = msg;
  t.className = "show " + (kind || "");
  clearTimeout(toast.t);
  toast.t = setTimeout(() => { t.className = ""; }, 3400);
}

// One save at a time. Without this, a second click or Ctrl+S held down sent a new item again before
// the first answer came back, and each one became its own copy. What is typed while a save is on its
// way is not part of it, so the unsaved mark comes back.
let saveBusy = false, edits = 0;
function oneSave(fn) {
  return async (...args) => {
    if (saveBusy) { toast("Still saving. Try again in a moment."); return false; }
    saveBusy = true;
    const seen = edits;
    try { return await fn(...args); }
    finally { saveBusy = false; if (edits !== seen) setDirty(true); }
  };
}
function setDirty(v) { dirty = v; $("#dirty").hidden = !v; }
function markDirty() { edits += 1; setDirty(true); countWords(); schedulePreview(); }
async function guard() { return !dirty || window.confirm("You have unsaved changes. Discard them?"); }
function slugify(s) {
  return s.normalize("NFKD").replace(/[\u0300-\u036f]/g, "").toLowerCase().replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "").slice(0, 80);
}
const enc = encodeURIComponent;
function story(slug) { return S.stories.find((s) => s.slug === slug); }
function fmt(n) { return n.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ","); }

function countWords() {
  const el = $("#wc"), ta = $("#md");
  if (!el || !ta) return;
  const n = (ta.value.replace(/[#*_>`\[\]()~-]/g, " ").match(/\S+/g) || []).length;
  el.textContent = fmt(n) + " words";
}

const PUB_TPL = `
<div class="fill">
  <div class="bar">
    <strong>Publish to a server</strong>
    <span class="grow"></span>
    <button id="d-test">Test connection</button>
    <button id="d-dry">Dry run</button>
    <button id="d-save">Save settings</button>
    <button id="d-go" class="primary">Build and publish</button>
    <button id="d-stop" class="danger" hidden>Stop</button>
  </div>
  <div class="pad">
    <label class="field">Method
      <select id="d-method">
        <option value="rsync">rsync over SSH (fastest, only sends what changed)</option>
        <option value="sftp">SFTP (OpenSSH)</option>
        <option value="ftps">FTPS (FTP with TLS)</option>
        <option value="ftp">FTP (unencrypted)</option>
        <option value="git">git push</option>
        <option value="folder">Copy to a local folder or mount</option>
      </select>
    </label>
    <div class="two" id="d-hostrow">
      <label class="field">Host <input id="d-host" placeholder="vps.example.com"></label>
      <label class="field">Port <input id="d-port" placeholder="22"></label>
    </div>
    <div class="two" id="d-userrow">
      <label class="field">User <input id="d-user" placeholder="deploy"></label>
      <label class="field">Password <input type="password" id="d-pass" placeholder="Leave blank to use an SSH key"></label>
    </div>
    <label id="d-remember"><input type="checkbox" id="d-save_password"> Remember the password in <span class="mono" id="d-secret-path"></span> (plain text, readable by your user only)</label>
    <label class="field" id="d-pathrow">Path <input id="d-path" placeholder="/var/www/example.com"><span class="hint">The folder on the server that the web server serves. Its contents are replaced by your site.</span></label>
    <label class="field" id="d-keyrow">SSH key file <input id="d-key" placeholder="Optional, for example ~/.ssh/id_ed25519"></label>
    <div class="two" id="d-gitrow">
      <label class="field">Git remote URL <input id="d-remote" placeholder="git@github.com:you/site.git"></label>
      <label class="field">Branch <input id="d-branch" placeholder="main"></label>
    </div>
    <label id="d-mirrorrow"><input type="checkbox" id="d-mirror"> Remove files on the server that are no longer part of the site</label>
    <label id="d-fullrow"><input type="checkbox" id="d-full_upload"> Upload every file, not only the ones that changed since the last publish</label>
    <p class="hint" id="d-mirrorhint"></p>
    <label id="d-srcrow"><input type="checkbox" id="d-include_sources"> Include the hidden source folder</label>
    <label id="d-passiverow"><input type="checkbox" id="d-passive"> Passive mode (leave this on unless the server says otherwise)</label>
    <label id="d-tlsrow"><input type="checkbox" id="d-insecure_tls"> Trust a self-signed certificate (FTPS only, weaker)</label>
    <p class="hint" id="d-tools"></p>
    <p class="hint" id="d-note"></p>
  </div>
  <pre class="log" id="d-log" aria-live="polite" aria-label="Publish log"></pre>
</div>`;

let pubTimer = null, pubSeen = 0;
const DEPLOY_BOOLS = ["mirror", "include_sources", "save_password", "passive", "insecure_tls", "full_upload"];

function readDeploy() {
  const o = { method: $("#d-method").value };
  ["host", "port", "user", "path", "key", "remote", "branch"].forEach((k) => { o[k] = $("#d-" + k).value.trim(); });
  DEPLOY_BOOLS.forEach((k) => { o[k] = $("#d-" + k).checked; });
  return o;
}

function pubSync(info) {
  const m = $("#d-method").value;
  const ssh = m === "rsync" || m === "sftp";
  const ftp = m === "ftp" || m === "ftps";
  $("#d-hostrow").hidden = !(ssh || ftp);
  $("#d-userrow").hidden = m === "folder";
  $("#d-remember").hidden = m === "folder";
  $("#d-keyrow").hidden = !(ssh || m === "git");
  $("#d-gitrow").hidden = m !== "git";
  $("#d-pathrow").hidden = m === "git";
  $("#d-srcrow").hidden = m !== "git";
  $("#d-passiverow").hidden = !ftp;
  $("#d-tlsrow").hidden = m !== "ftps";
  $("#d-mirrorrow").hidden = m === "git";
  $("#d-mirrorhint").hidden = m === "git";
  $("#d-fullrow").hidden = !(m === "sftp" || ftp || m === "folder");
  $("#d-mirrorhint").textContent = m === "rsync"
    ? "rsync mirrors the folder: anything there that is not part of the site is deleted, apart from hidden files. The first publish to a new folder asks before doing that."
    : "Only files that an earlier publish sent are removed. Nothing else on the server is touched.";
  const t = info.tools || {};
  const notes = [];
  if (ssh && !t[m === "rsync" ? "rsync" : "sftp"]) notes.push((m === "rsync" ? "rsync" : "sftp") + " is not installed on this machine, so this method will not work yet.");
  if (ssh && !t.sshpass) notes.push("sshpass is not installed, so a password cannot be handed to ssh. Use an SSH key, or install sshpass.");
  if (m === "git" && !t.git) notes.push("git is not installed on this machine.");
  if (m === "ftp") notes.push("Plain FTP sends your password and files in the clear. Prefer FTPS or SFTP.");
  if (m === "rsync") notes.push("rsync only transfers what changed, so repeat publishes are quick.");
  if (m === "sftp" || ftp || m === "folder") notes.push("Only files that changed since the last publish to this target are sent; the first publish sends everything.");
  if (m === "git") notes.push("For GitHub or GitLab pages, or a bare repo on your VPS with a post-receive hook that checks the files out into the web root.");
  $("#d-note").textContent = notes.join(" ");
  $("#d-tools").textContent = "On this machine: " + ["rsync", "ssh", "sftp", "sshpass", "git"]
    .map((x) => x + (t[x] ? " yes" : " no")).join(", ") + ". The password can also come from the "
    + info.env_var + " environment variable.";
}

function pubLog(lines, clear) {
  const el = $("#d-log");
  if (!el) return;
  if (clear) el.textContent = "";
  lines.forEach((l) => { el.textContent += l + "\n"; });
  el.scrollTop = el.scrollHeight;
}

async function pollJob() {
  try {
    const r = await api("GET", "publish/status?since=" + pubSeen);
    if (r.lines.length) { pubLog(r.lines); pubSeen = r.total; }
    if (r.running) { pubTimer = setTimeout(pollJob, 600); return; }
    pubTimer = null;
    pubBusy(false);
    if (r.ok === true) toast(r.what + " finished");
    else if (r.ok === false) toast(r.what + " failed. See the log.", "bad");
  } catch (e) { pubTimer = null; toast(e.message, "bad"); }
}

function pubBusy(on) {
  $$("#left .bar button").forEach((b) => { b.disabled = on; });
  const stop = $("#d-stop");
  if (stop) { stop.hidden = !on; stop.disabled = false; }
}

async function pubRun(kind, confirmed) {
  if (pubTimer) return;
  const body = readDeploy();
  body.password = $("#d-pass").value;
  body.dry = kind === "dry";
  body.test = kind === "test";
  if (confirmed) body.confirm_mirror = true;
  try {
    const r = await api("POST", "publish", body);
    if (r.needs_confirm) {
      if (window.confirm(r.message)) return pubRun(kind, true);
      return;
    }
    pubSeen = 0;
    pubLog([], true);
    pubBusy(true);
    setDirty(false);
    pollJob();
  } catch (e) {
    pubBusy(false);
    toast(e.message, "bad");
  }
}

async function pubStop() {
  try { $("#d-stop").disabled = true; await api("POST", "publish/cancel"); }
  catch (e) { toast(e.message, "bad"); }
}

const saveDeploy = oneSave(async () => {
  try {
    const body = readDeploy();
    body.password = $("#d-pass").value;
    const r = await api("PUT", "deploy", body);
    setDirty(false);
    $("#d-pass").value = "";
    $("#d-pass").placeholder = r.has_password ? "Saved password in use. Type to change it." : "Leave blank to use an SSH key";
    toast("Publish settings saved");
  } catch (e) { toast(e.message, "bad"); }
});

async function openPublish() {
  const info = await api("GET", "deploy");
  view = { type: "publish" };
  $("#left").innerHTML = PUB_TPL;
  const d = info.deploy;
  $("#d-method").value = d.method;
  ["host", "port", "user", "path", "key", "remote", "branch"].forEach((k) => { $("#d-" + k).value = d[k] || ""; });
  DEPLOY_BOOLS.forEach((k) => { $("#d-" + k).checked = !!d[k]; });
  $("#d-secret-path").textContent = info.secret_path;
  if (info.has_password) $("#d-pass").placeholder = "Saved password in use. Type to change it.";
  $("#d-method").addEventListener("change", () => { pubSync(info); markDirty(); });
  $$("#left input").forEach((i) => i.addEventListener(i.type === "checkbox" ? "change" : "input", markDirty));
  $("#d-save").addEventListener("click", saveDeploy);
  $("#d-go").addEventListener("click", () => pubRun("publish"));
  $("#d-dry").addEventListener("click", () => pubRun("dry"));
  $("#d-test").addEventListener("click", () => pubRun("test"));
  $("#d-stop").addEventListener("click", pubStop);
  pubSync(info);
  renderSide();
  if (info.running) { pubSeen = 0; pubBusy(true); pollJob(); }
}

/* ---------- preview ---------- */
let pvMode = "desktop";
try { pvMode = localStorage.getItem("storygen-preview") || "desktop"; } catch (e) { /* ignore */ }

function fitPreview() {
  const wrap = $("#pv-wrap"), f = $("#preview");
  const W = wrap.clientWidth, H = wrap.clientHeight;
  if (!W || !H) return;
  const target = pvMode === "desktop" ? 1280 : pvMode === "mobile" ? 390 : W;
  const s = Math.min(1, W / target);
  f.style.width = target + "px";
  f.style.height = (H / s) + "px";
  f.style.transform = "translateX(" + Math.max(0, (W - target * s) / 2) + "px) scale(" + s + ")";
  $$("#pv-size button").forEach((b) => b.classList.toggle("on", b.dataset.pv === pvMode));
}

$$("#pv-size button").forEach((b) => b.addEventListener("click", () => {
  pvMode = b.dataset.pv;
  try { localStorage.setItem("storygen-preview", pvMode); } catch (e) { /* ignore */ }
  fitPreview();
}));
new ResizeObserver(fitPreview).observe($("#pv-wrap"));

function schedulePreview() { clearTimeout(timer); timer = setTimeout(renderPreview, 280); }

function storyPayload() {
  return {
    view: "story", slug: view.slug, title: $("#s-title").value, subtitle: $("#s-subtitle").value,
    author: $("#s-author").value, blurb: $("#s-blurb").value, cover: $("#s-cover").value,
    genres: $("#s-genres").value, warnings: $("#s-warnings").value, series: $("#s-series").value,
    series_no: $("#s-series_no").value, status: $("#s-status").value, kind: $("#s-kind").value,
    markdown: $("#md").value,
  };
}

function previewPayload() {
  switch (view.type) {
    case "home": return { view: "home", markdown: $("#md").value };
    case "page": return { view: "page", slug: view.slug, title: $("#g-title").value, description: $("#g-desc").value, markdown: $("#md").value };
    case "story": return storyPayload();
    case "chapter": return {
      view: "chapter", story: $("#c-story").value, orig_story: view.story || "", orig_slug: view.slug || "",
      new_slug: $("#c-slug").value, title: $("#c-title").value, date: $("#c-date").value,
      note: $("#c-note").value, markdown: $("#md").value,
    };
    case "css": return { view: "css", target: $("#css-target").value, css: themeCss($("#css").value), layout: $("#layout").value };
    case "settings": return { view: "settings", target: "home", site: readSettings() };
  }
  return null;
}

let previewNo = 0;
async function renderPreview() {
  const p = previewPayload();
  if (!p) return;
  const no = ++previewNo;
  try {
    const r = await api("POST", "preview", p);
    if (no !== previewNo) return;  // a newer one is on its way or already shown
    const f = $("#preview");
    let y = 0;
    try { y = f.contentWindow.scrollY || 0; } catch (e) { y = 0; }
    f.onload = () => { try { f.contentWindow.scrollTo(0, y); } catch (e) { /* ignore */ } };
    f.srcdoc = r.html;
  } catch (e) { toast(e.message, "bad"); }
}

/* ---------- markdown toolbar ---------- */
function applyMd(ta, kind) {
  const s = ta.selectionStart, e = ta.selectionEnd, sel = ta.value.slice(s, e);
  const wrap = (a, b, ph) => {
    const t = sel || ph;
    ta.setRangeText(a + t + b, s, e, "end");
    ta.setSelectionRange(s + a.length, s + a.length + t.length);
  };
  const prefix = (p) => {
    const ls = ta.value.lastIndexOf("\n", s - 1) + 1;
    ta.setRangeText(p, ls, ls, "preserve");
    ta.setSelectionRange(s + p.length, e + p.length);
  };
  if (kind === "bold") wrap("**", "**", "bold text");
  else if (kind === "italic") wrap("*", "*", "italic text");
  else if (kind === "link") wrap("[", "](https://)", "link text");
  else if (kind === "heading") prefix("## ");
  else if (kind === "quote") prefix("> ");
  else if (kind === "break") {
    const before = ta.value.slice(0, s);
    const lead = before && !before.endsWith("\n\n") ? (before.endsWith("\n") ? "\n" : "\n\n") : "";
    ta.setRangeText(lead + "* * *\n\n", s, e, "end");
  }
  ta.dispatchEvent(new Event("input"));
  ta.focus();
}

async function uploadImage(file) {
  const r = await fetch("/api/upload?name=" + enc(file.name), { method: "POST", headers: { "X-Token": TOKEN }, body: file });
  const d = await r.json();
  if (!r.ok) throw new Error(d.error || "Upload failed");
  return d.path;
}

function bindEditor() {
  const ta = $("#md");
  ta.addEventListener("input", markDirty);
  $$(".md-tools button").forEach((b) => b.addEventListener("click", () => {
    if (b.dataset.md === "image") pickImages(ta); else applyMd(ta, b.dataset.md);
  }));
  wireImages(ta);
  countWords();
}

/* ---------- sidebar ---------- */
function renderTop() { $("#folder").textContent = S.folder; $("#folder").title = S.folder; }

function renderSide() {
  const side = $("#side");
  side.innerHTML = "";
  const item = (label, cls, active, fn, chip) => {
    const b = document.createElement("button");
    b.className = "item " + cls + (active ? " active" : "");
    const t = document.createElement("span"); t.className = "t"; t.textContent = label; b.appendChild(t);
    if (chip) { const c = document.createElement("span"); c.className = "chip " + (chip[1] || ""); c.textContent = chip[0]; b.appendChild(c); }
    b.addEventListener("click", fn);
    side.appendChild(b);
  };
  const h = (t) => { const e = document.createElement("h3"); e.textContent = t; side.appendChild(e); };
  item("Library page", "", view.type === "home", () => go(openHome));
  S.pages.forEach((p) => item(p.title, "", view.type === "page" && view.slug === p.slug, () => go(() => openPage(p.slug))));
  h("Stories");
  if (!S.stories.length) {
    const e = document.createElement("div"); e.className = "empty"; e.textContent = "No stories yet. Use New story in the top bar."; side.appendChild(e);
  }
  S.stories.forEach((s) => {
    const chip = s.draft ? ["Draft", "draft"] : (s.kind === "single" ? ["Single"] : [String(s.chapters.length)]);
    item(s.title, "story", view.type === "story" && view.slug === s.slug, () => go(() => openStory(s.slug)), chip);
    s.chapters.forEach((c) => item(c.title, "chapter", view.type === "chapter" && view.story === s.slug && view.slug === c.slug,
      () => go(() => openChapter(s.slug, c.slug)), c.draft ? ["Draft", "draft"] : null));
    if (s.kind !== "single") item("+ New chapter", "add", false, () => go(() => openChapter(null, null, s.slug)));
  });
}

async function refresh() { S = await api("GET", "state"); renderTop(); renderSide(); }
async function go(fn) {
  if (!(await guard())) return;
  setDirty(false);
  try { await fn(); } catch (e) { toast(e.message, "bad"); }
}

/* ---------- library page ---------- */
async function openHome() {
  const d = await api("GET", "home");
  view = { type: "home" };
  $("#left").innerHTML = HOME_TPL.replace("MDTOOLS", MD_TOOLS);
  $("#md").value = d.markdown;
  $("#h-save").addEventListener("click", saveHome);
  bindEditor();
  renderSide();
  renderPreview();
}

const saveHome = oneSave(async () => {
  try { await api("PUT", "home", { markdown: $("#md").value }); setDirty(false); toast("Saved"); }
  catch (e) { toast(e.message, "bad"); }
});

/* ---------- extra pages ---------- */
async function newPage() {
  const title = window.prompt("Page title, for example About or Contact");
  if (!title || !title.trim()) return;
  const r = await api("POST", "pages", { title: title.trim() });
  await refresh();
  await openPage(r.slug);
}

async function openPage(slug) {
  const d = await api("GET", "pages/" + enc(slug));
  view = { type: "page", slug };
  $("#left").innerHTML = PAGE_TPL.replace("MDTOOLS", MD_TOOLS);
  $("#g-title").value = d.page.title;
  $("#g-slug").value = d.page.slug;
  $("#g-desc").value = d.page.description || "";
  $("#md").value = d.markdown;
  ["#g-title", "#g-slug", "#g-desc"].forEach((id) => $(id).addEventListener("input", markDirty));
  $("#g-save").addEventListener("click", savePage);
  $("#g-delete").addEventListener("click", deletePage);
  bindEditor();
  renderSide();
  renderPreview();
}

const savePage = oneSave(async () => {
  try {
    const r = await api("PUT", "pages/" + enc(view.slug), { title: $("#g-title").value, new_slug: $("#g-slug").value, description: $("#g-desc").value, markdown: $("#md").value });
    view.slug = r.slug;
    $("#g-slug").value = r.slug;
    setDirty(false);
    await refresh();
    toast("Saved");
  } catch (e) { toast(e.message, "bad"); }
});

async function deletePage() {
  if (!window.confirm("Delete this page? The markdown file is moved to .storygen/trash.")) return;
  try {
    await api("DELETE", "pages/" + enc(view.slug));
    setDirty(false);
    await refresh();
    await openHome();
    toast("Page deleted");
  } catch (e) { toast(e.message, "bad"); }
}

/* ---------- stories ---------- */
async function newStory() {
  const title = window.prompt("Story title");
  if (!title || !title.trim()) return;
  const kind = window.confirm("Is this a single piece, with no chapters?\n\nOK for a single short story, Cancel for something with chapters.") ? "single" : "chaptered";
  const r = await api("POST", "stories", { title: title.trim(), kind });
  await refresh();
  await openStory(r.slug);
  toast("Story created");
}

async function openStory(slug) {
  const d = await api("GET", "stories/" + enc(slug));
  const s = d.story;
  view = { type: "story", slug };
  $("#left").innerHTML = STORY_TPL.replace("MDTOOLS", MD_TOOLS);
  const st = $("#s-status");
  S.statuses.forEach((x) => { const o = document.createElement("option"); o.value = x.id; o.textContent = x.label; st.appendChild(o); });
  st.value = s.status;
  $("#s-kind").value = s.kind;
  $("#s-title").value = s.title;
  $("#s-slug").value = s.slug;
  $("#s-draft").checked = !!s.draft;
  ["subtitle", "author", "blurb", "cover", "warnings", "series", "series_no", "description"].forEach((k) => { $("#s-" + k).value = s[k] || ""; });
  $("#s-genres").value = (s.genres || []).join(", ");
  $("#s-started").value = s.started || "";
  $("#s-completed").value = s.completed || "";
  $("#md").value = d.markdown;
  $$("#left input, #left textarea, #left select").forEach((i) => {
    if (i.id === "md" || i.type === "file") return;
    i.addEventListener(i.type === "checkbox" ? "change" : "input", markDirty);
  });
  $("#s-kind").addEventListener("change", syncStoryForm);
  $("#s-save").addEventListener("click", saveStory);
  $("#s-delete").addEventListener("click", deleteStory);
  $("#s-up").addEventListener("click", () => moveStory(-1));
  $("#s-down").addEventListener("click", () => moveStory(1));
  $("#s-new").addEventListener("click", () => go(() => openChapter(null, null, view.slug)));
  $("#s-cover-pick").addEventListener("click", () => $("#cover-file").click());
  $("#cover-file").addEventListener("change", async (ev) => {
    const f = ev.target.files[0];
    ev.target.value = "";
    if (!f) return;
    try { $("#s-cover").value = await uploadImage(f); markDirty(); toast("Cover uploaded"); }
    catch (e) { toast(e.message, "bad"); }
  });
  if (!s.blurb && !s.cover) $("#s-details").open = true;
  syncStoryForm();
  renderChapterRows();
  bindEditor();
  renderSide();
  renderPreview();
}

function syncStoryForm() {
  const single = $("#s-kind").value === "single";
  $("#s-chapbox").hidden = single;
  $("#s-md-hint").textContent = single
    ? "The story itself. It appears on the story page under the blurb."
    : "Optional foreword, shown on the story page above the chapter list.";
  $("#md").placeholder = single ? "Write the story here" : "Optional foreword";
  const i = S.stories.findIndex((x) => x.slug === view.slug);
  $("#s-up").disabled = i <= 0;
  $("#s-down").disabled = i < 0 || i >= S.stories.length - 1;
}

function renderChapterRows() {
  const box = $("#s-chapters");
  const s = story(view.slug);
  box.innerHTML = "";
  if (!s || !s.chapters.length) {
    const e = document.createElement("div"); e.className = "empty"; e.textContent = "No chapters yet.";
    box.appendChild(e);
    $("#s-total").textContent = "";
    return;
  }
  let total = 0;
  s.chapters.forEach((c, i) => {
    total += c.words || 0;
    const row = document.createElement("div"); row.className = "ch-row";
    const n = document.createElement("span"); n.className = "n"; n.textContent = String(i + 1); row.appendChild(n);
    const t = document.createElement("span"); t.className = "t"; t.textContent = c.title + (c.draft ? " (draft)" : ""); row.appendChild(t);
    const w = document.createElement("span"); w.className = "words"; w.textContent = c.words ? fmt(c.words) : ""; row.appendChild(w);
    const mk = (label, dis, fn) => { const b = document.createElement("button"); b.textContent = label; b.disabled = dis; b.addEventListener("click", fn); row.appendChild(b); };
    mk("Up", i === 0, () => reorder(i, i - 1));
    mk("Down", i === s.chapters.length - 1, () => reorder(i, i + 1));
    mk("Edit", false, () => go(() => openChapter(s.slug, c.slug)));
    box.appendChild(row);
  });
  $("#s-total").textContent = fmt(total) + " words across " + s.chapters.length + " chapter(s)";
}

async function saveOrder(slug, order) {
  await api("POST", "stories/" + enc(slug) + "/order", { chapters: order });
  await refresh();
  if (view.type === "story") renderChapterRows();
  schedulePreview();
}

async function reorder(i, j) {
  const list = story(view.slug).chapters.map((c) => c.slug);
  list.splice(j, 0, list.splice(i, 1)[0]);
  try { await saveOrder(view.slug, list); } catch (e) { toast(e.message, "bad"); }
}

const saveStory = oneSave(async () => {
  const body = storyPayload();
  delete body.view;
  body.new_slug = $("#s-slug").value;
  body.draft = $("#s-draft").checked;
  body.description = $("#s-description").value;
  body.started = $("#s-started").value;
  body.completed = $("#s-completed").value;
  try {
    const r = await api("PUT", "stories/" + enc(view.slug), body);
    view.slug = r.slug;
    $("#s-slug").value = r.slug;
    setDirty(false);
    await refresh();
    renderChapterRows();
    syncStoryForm();
    toast("Saved");
  } catch (e) { toast(e.message, "bad"); }
});

async function moveStory(dir) {
  try { await api("POST", "stories/" + enc(view.slug) + "/move", { dir }); await refresh(); syncStoryForm(); schedulePreview(); }
  catch (e) { toast(e.message, "bad"); }
}

async function deleteStory() {
  const s = story(view.slug);
  const n = s ? s.chapters.length : 0;
  if (!window.confirm("Delete \"" + (s ? s.title : view.slug) + "\"" + (n ? " and its " + n + " chapter(s)" : "") + "?\n\nThe markdown files are moved to .storygen/trash, not destroyed.")) return;
  try {
    await api("DELETE", "stories/" + enc(view.slug));
    setDirty(false);
    await refresh();
    await openHome();
    toast("Story deleted");
  } catch (e) { toast(e.message, "bad"); }
}

/* ---------- chapters ---------- */
async function openChapter(storySlug, slug, forStory) {
  const withChapters = S.stories.filter((s) => s.kind !== "single");
  if (!withChapters.length) {
    toast("Create a story with chapters first.", "bad");
    return;
  }
  let ch = { title: "", slug: "", draft: false, note: "", date: "" }, markdown = "", where = forStory || storySlug;
  if (slug) {
    const d = await api("GET", "chapters/" + enc(storySlug) + "/" + enc(slug));
    ch = d.chapter; markdown = d.markdown; where = d.story;
  }
  if (!where || !withChapters.some((s) => s.slug === where)) {
    where = (view.type === "story" && story(view.slug) && story(view.slug).kind !== "single" && view.slug)
      || (view.type === "chapter" && view.story) || withChapters[0].slug;
  }
  view = { type: "chapter", story: slug ? where : "", slug: slug || "" };
  $("#left").innerHTML = CHAP_TPL.replace("MDTOOLS", MD_TOOLS);
  const sel = $("#c-story");
  withChapters.forEach((s) => { const o = document.createElement("option"); o.value = s.slug; o.textContent = s.title; sel.appendChild(o); });
  sel.value = where;
  $("#c-storyslug").textContent = where;
  $("#c-title").value = ch.title;
  $("#c-slug").value = ch.slug;
  $("#c-date").value = ch.date || new Date().toLocaleDateString("en-CA");
  $("#c-draft").checked = !!ch.draft;
  $("#c-note").value = ch.note || "";
  $("#md").value = markdown;
  if (ch.note) $("#c-notebox").open = true;
  slugTouched = !!slug;
  $("#c-title").addEventListener("input", () => { if (!slugTouched) $("#c-slug").value = slugify($("#c-title").value); markDirty(); });
  $("#c-slug").addEventListener("input", () => { slugTouched = true; markDirty(); });
  ["#c-date", "#c-note"].forEach((id) => $(id).addEventListener("input", markDirty));
  $("#c-draft").addEventListener("change", markDirty);
  sel.addEventListener("change", () => { $("#c-storyslug").textContent = sel.value; markDirty(); });
  $("#c-save").addEventListener("click", saveChapter);
  $("#c-delete").addEventListener("click", deleteChapter);
  $("#c-up").addEventListener("click", () => moveChapter(-1));
  $("#c-down").addEventListener("click", () => moveChapter(1));
  $("#c-import").addEventListener("click", () => $("#c-file").click());
  $("#c-file").addEventListener("change", importFile);
  syncChapterButtons();
  bindEditor();
  renderSide();
  renderPreview();
  if (!slug) $("#c-title").focus();
}

function syncChapterButtons() {
  const saved = !!view.slug;
  $("#c-delete").hidden = !saved;
  $("#c-up").hidden = $("#c-down").hidden = !saved;
  if (!saved) return;
  const s = story(view.story);
  const i = s ? s.chapters.findIndex((c) => c.slug === view.slug) : -1;
  $("#c-up").disabled = i <= 0;
  $("#c-down").disabled = i < 0 || i >= s.chapters.length - 1;
}

function importFile(ev) {
  const f = ev.target.files[0];
  ev.target.value = "";
  if (!f) return;
  const ta = $("#md");
  if (ta.value.trim() && !window.confirm("Replace the text in the editor with " + f.name + "?")) return;
  const rd = new FileReader();
  rd.onload = () => {
    const text = String(rd.result).replace(/\r\n?/g, "\n");
    ta.value = text;
    if (!$("#c-title").value.trim()) {
      const first = text.split("\n").find((l) => l.trim()) || "";
      const m = first.match(/^\s*#\s+(.+?)\s*#*\s*$/);
      const title = m ? m[1] : f.name.replace(/\.[^.]+$/, "").replace(/[-_]+/g, " ");
      $("#c-title").value = title.charAt(0).toUpperCase() + title.slice(1);
      if (!slugTouched) $("#c-slug").value = slugify($("#c-title").value);
    }
    markDirty();
    toast("Imported " + f.name + ". Save to keep it.");
  };
  rd.onerror = () => toast("Could not read that file.", "bad");
  rd.readAsText(f);
}

const saveChapter = oneSave(async () => {
  const body = {
    story: $("#c-story").value, orig_story: view.story || "", orig_slug: view.slug || "",
    new_slug: $("#c-slug").value, title: $("#c-title").value, date: $("#c-date").value,
    note: $("#c-note").value, draft: $("#c-draft").checked, markdown: $("#md").value,
  };
  try {
    const r = await api("POST", "chapters", body);
    view.story = r.story; view.slug = r.slug;
    $("#c-slug").value = r.slug;
    $("#c-storyslug").textContent = r.story;
    slugTouched = true;
    setDirty(false);
    await refresh();
    syncChapterButtons();
    toast(r.chapter.draft ? "Saved as draft" : "Saved, " + fmt(r.chapter.words) + " words");
  } catch (e) { toast(e.message, "bad"); }
});

async function moveChapter(dir) {
  const s = story(view.story);
  const list = s.chapters.map((c) => c.slug);
  const i = list.indexOf(view.slug), j = i + dir;
  if (i < 0 || j < 0 || j >= list.length) return;
  list.splice(j, 0, list.splice(i, 1)[0]);
  try { await saveOrder(view.story, list); syncChapterButtons(); } catch (e) { toast(e.message, "bad"); }
}

async function deleteChapter() {
  if (!window.confirm("Delete this chapter? The markdown file is moved to .storygen/trash.")) return;
  try {
    const where = view.story;
    await api("DELETE", "chapters/" + enc(view.story) + "/" + enc(view.slug));
    setDirty(false);
    await refresh();
    await openStory(where);
    toast("Chapter deleted");
  } catch (e) { toast(e.message, "bad"); }
}

/* ---------- css ---------- */
async function openCss() {
  const d = await api("GET", "css");
  view = { type: "css" };
  $("#left").innerHTML = CSS_TPL;
  const th = $("#theme");
  const groups = {};
  S.themes.forEach((t) => {
    if (!groups[t.group]) { groups[t.group] = document.createElement("optgroup"); groups[t.group].label = t.group + " themes"; th.appendChild(groups[t.group]); }
    const o = document.createElement("option"); o.value = t.id; o.textContent = t.label; groups[t.group].appendChild(o);
  });
  const tg = $("#css-target");
  const opt = (v, label) => { const o = document.createElement("option"); o.value = v; o.textContent = label; tg.appendChild(o); };
  opt("home", "Library page");
  S.pages.forEach((p) => opt("page:" + p.slug, "Page: " + p.title));
  S.stories.forEach((s) => {
    opt("story:" + s.slug, "Story: " + s.title);
    s.chapters.forEach((c) => opt("chapter:" + s.slug + "/" + c.slug, "   " + s.title + ": " + c.title));
  });
  $("#css").value = d.css;
  $("#css").addEventListener("input", markDirty);
  themeWire();
  tg.addEventListener("change", renderPreview);
  $("#css-save").addEventListener("click", saveCss);
  $("#apply-theme").addEventListener("click", applyTheme);
  $("#jump-global").addEventListener("click", () => jumpTo("GLOBAL THEME"));
  $("#jump-pages").addEventListener("click", () => jumpTo("PAGE SPECIFIC RULES"));
  layoutPicker();
  renderSide();
  renderPreview();
}

function layoutPicker() {
  const sel = $("#layout");
  S.layouts.forEach((l) => { const o = document.createElement("option"); o.value = l.id; o.textContent = l.label; sel.appendChild(o); });
  sel.value = S.site.layout || "classic";
  const describe = () => {
    const l = S.layouts.find((x) => x.id === sel.value);
    const pending = sel.value !== (S.site.layout || "classic");
    $("#layout-desc").textContent = (l ? l.desc : "") + (pending ? " (Previewing, not saved yet.)" : "");
  };
  describe();
  sel.addEventListener("change", () => { describe(); renderPreview(); });
  $("#apply-layout").addEventListener("click", async () => {
    try {
      await api("PUT", "settings", { layout: sel.value });
      await refresh();
      describe();
      toast("Layout saved");
    } catch (e) { toast(e.message, "bad"); }
  });
}

/* ---------- text size settings ---------- */
const TEXT_TPL = `
<style>#tx-box{margin:18px 0 0;padding:10px 14px 14px;border:1px solid rgba(127,127,127,.4);border-radius:8px}#tx-box legend{font-weight:600;padding:0 4px}#tx-box .field{display:block;margin:10px 0}</style>
<fieldset id="tx-box"><legend>Text size</legend>
  <p class="hint">These work with every theme and layout. Use them when a theme's font reads small, or to make the whole site easier to read.</p>
  <label class="field">Text size <span style="display:flex;align-items:center;gap:10px;margin-top:4px"><input type="range" id="tx-scale-r" min="70" max="200" step="5" style="flex:1"><input type="number" id="tx-scale" min="70" max="200" step="5" style="max-width:90px"> %</span><span class="hint">Grows or shrinks every piece of text by the same amount. 100% is the theme's own size.</span></label>
  <label class="field">Smallest text <select id="tx-min">MINOPTS</select><span class="hint">Nothing on the site is drawn smaller than this, including small print like dates, captions, menu notes and badges. Bigger text is left alone.</span></label>
  <p><button type="button" id="tx-reset">Back to 100% with no minimum</button></p>
</fieldset>`;

function textFieldset() {
  const sizes = [0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24];
  return TEXT_TPL.replace("MINOPTS", sizes.map((n) => '<option value="' + n + '">' + (n ? n + " px" : "No minimum") + "</option>").join(""));
}

function textFill(t) {
  t = t || {};
  const sc = parseInt(t.scale, 10) || 100;
  document.getElementById("tx-scale").value = sc;
  document.getElementById("tx-scale-r").value = sc;
  const sel = document.getElementById("tx-min");
  const want = String(parseInt(t.min, 10) || 0);
  if (![...sel.options].some((o) => o.value === want)) sel.appendChild(new Option(want + " px", want));
  sel.value = want;
}

function textRead() {
  const n = document.getElementById("tx-scale");
  if (!n) return undefined;
  return { scale: Math.max(70, Math.min(200, parseInt(n.value, 10) || 100)), min: parseInt(document.getElementById("tx-min").value, 10) || 0 };
}

function textWire(onChange) {
  if (!document.getElementById("tx-box")) return;
  textFill(S.site.text);
  const n = document.getElementById("tx-scale"), r = document.getElementById("tx-scale-r");
  r.addEventListener("input", () => { n.value = r.value; onChange(); });
  n.addEventListener("input", () => { r.value = n.value; onChange(); });
  document.getElementById("tx-min").addEventListener("change", onChange);
  document.getElementById("tx-reset").addEventListener("click", () => { textFill({ scale: 100, min: 0 }); onChange(); });
}

/* ---------- framed layout settings ---------- */
const FR_TEXT = ["top_bar", "notice", "left_image", "right_image", "nav_title", "nav_note"];
const FRAME_TPL = `
<fieldset id="fr-box"><legend>Framed layout</legend>
  <details id="fr-more"><summary>Settings for the Framed layout</summary>
  <p class="hint">These apply when the layout is Framed, which you pick under Layout and CSS. It has the same page structure as Secure portal, with the colors and fonts from your theme. Leave a box empty to hide that part of the page.</p>
  <label class="field">Bar across the top <input id="fr-top_bar" maxlength="200" placeholder="An announcement, a motto, or leave empty"></label>
  <label><input type="checkbox" id="fr-bottom_bar"> Repeat the bar at the bottom of the page</label>
  <label class="field">Notice box <textarea id="fr-notice" rows="4"></textarea><span class="hint">Shown above the page. Each line here is its own line, and the first one is bold. Blank lines are skipped.</span></label>
  <label class="field">Image left of the title <input id="fr-left_image" maxlength="400" placeholder="assets/logo.png or a full URL"></label>
  <label class="field">Image right of the title <input id="fr-right_image" maxlength="400" placeholder="assets/badge.png or a full URL"><span class="hint">Shown up to 160 by 96 pixels. Hidden on phones.</span></label>
  <label class="field">Menu heading <input id="fr-nav_title" maxlength="60"></label>
  <label class="field">Note under the menu <textarea id="fr-nav_note" rows="2"></textarea></label>
  <label class="field">Frame width in pixels <input type="number" id="fr-width" min="640" max="1600" step="10" style="max-width:120px"></label>
  <p><button type="button" id="fr-reset">Reset these settings</button></p>
  </details>
</fieldset>`;

function frameFieldset() { return FRAME_TPL; }

function frameFill(f) {
  f = f || {};
  const g = (k) => document.getElementById("fr-" + k);
  FR_TEXT.forEach((k) => { if (g(k)) g(k).value = f[k] == null ? "" : f[k]; });
  if (g("bottom_bar")) g("bottom_bar").checked = !!f.bottom_bar;
  if (g("width")) g("width").value = f.width || 960;
}

function frameRead() {
  const g = (k) => document.getElementById("fr-" + k);
  if (!g("top_bar")) return undefined;
  const o = {};
  FR_TEXT.forEach((k) => { o[k] = g(k).value; });
  o.bottom_bar = g("bottom_bar").checked;
  o.width = parseInt(g("width").value, 10) || 960;
  return o;
}

function frameWire(onChange) {
  const box = document.getElementById("fr-box");
  if (!box) return;
  frameFill(S.site.frame || S.frame_defaults);
  document.getElementById("fr-more").open = S.site.layout === "frame";
  box.querySelectorAll("input, textarea").forEach((i) => i.addEventListener(i.type === "checkbox" ? "change" : "input", onChange));
  document.getElementById("fr-reset").addEventListener("click", () => {
    if (!window.confirm("Put every Framed setting back to its default? Save settings afterwards to keep it.")) return;
    frameFill(S.frame_defaults);
    onChange();
  });
}

/* ---------- portal layout settings ---------- */
const PT_COLORS = [["banner_bg", "Banner background"], ["banner_line", "Banner edges"], ["banner_text", "Banner text"],
  ["warn_text", "Warning text"], ["heading", "Headings and bullets"], ["highlight", "Highlights"],
  ["visited", "Visited links"], ["term", "Code text"], ["frame", "Frame lines"]];
const PT_TEXT = ["banner", "warning", "seal_text", "seal_caption", "nav_title", "nav_note", "construction", "webring",
  "counter_label", "counter", "counter_note", "badges"];
const PT_BOOL = ["banner_bottom", "warning_big", "blink", "chrome", "flag", "seal"];
const PORTAL_TPL = `
<style>#pt-box,#fr-box{margin:18px 0 0;padding:10px 14px 14px;border:1px solid rgba(127,127,127,.4);border-radius:8px}#pt-box legend,#fr-box legend{font-weight:600;padding:0 4px}#pt-box summary,#fr-box summary{cursor:pointer;margin:2px 0 4px}#pt-box details>label:not(.field),#fr-box details>label:not(.field){display:block;margin:6px 0}#pt-box textarea,#fr-box textarea{display:block;width:100%;box-sizing:border-box;padding:6px 8px;border-radius:6px;font:inherit}#pt-box .field,#fr-box .field{display:block;margin:10px 0}</style>
<fieldset id="pt-box"><legend>Secure portal layout</legend>
  <details id="pt-more"><summary>Settings for the Secure portal layout</summary>
  <p class="hint">These apply when the layout is Secure portal, which you pick under Layout and CSS. Leave a box empty to hide that part of the page.</p>
  <label class="field">Classification banner <input id="pt-banner" maxlength="200"></label>
  <label><input type="checkbox" id="pt-banner_bottom"> Repeat the banner at the bottom of the page</label>
  <label class="field">Warning box <textarea id="pt-warning" rows="6" wrap="off" spellcheck="false" style="font-family:ui-monospace,monospace"></textarea><span class="hint">Each line here is its own line on the page. Blank lines are skipped.</span></label>
  <label><input type="checkbox" id="pt-warning_big"> Make the first warning line larger</label>
  <label><input type="checkbox" id="pt-blink"> Blink the first warning line</label>
  <label><input type="checkbox" id="pt-chrome"> Chrome gradient on the site title</label>
  <label><input type="checkbox" id="pt-flag"> Waving flag left of the title</label>
  <label><input type="checkbox" id="pt-seal"> Seal right of the title</label>
  <label class="field">Seal text <textarea id="pt-seal_text" rows="3" placeholder="SEAL OF&#10;&#9733;&#10;O.S.M.O."></textarea><span class="hint">Up to three short lines. A line of one or two characters is drawn large. Empty uses SEAL OF, a star and the site's initials.</span></label>
  <label class="field">Seal caption <input id="pt-seal_caption" maxlength="60"></label>
  <label class="field">Menu heading <input id="pt-nav_title" maxlength="60"></label>
  <label class="field">Note under the menu <textarea id="pt-nav_note" rows="2"></textarea></label>
  <label class="field">Under construction strip <input id="pt-construction" maxlength="200"></label>
  <label class="field">Webring name <input id="pt-webring" maxlength="120"><span class="hint">Its Prev, Random, List Sites and Next links all point to #.</span></label>
  <label class="field">Hit counter label <input id="pt-counter_label" maxlength="80"></label>
  <label class="field">Hit counter digits <input id="pt-counter" maxlength="12" style="max-width:160px"></label>
  <label class="field">Text after the counter <input id="pt-counter_note" maxlength="120"></label>
  <label class="field">Badges <textarea id="pt-badges" rows="4"></textarea><span class="hint">One 88x31 badge per line, up to 12.</span></label>
  <label class="field">Frame width in pixels <input type="number" id="pt-width" min="640" max="1600" step="10" style="max-width:120px"></label>
  <div class="field"><span>Colors</span><div style="display:grid;grid-template-columns:repeat(auto-fill,minmax(190px,1fr));gap:6px 14px;margin-top:4px">PTCOLORS</div>
  <span class="hint">The page, panel, text, link and font colors come from the theme. The Secure portal theme is the one this layout was made with.</span></div>
  <p><button type="button" id="pt-reset">Reset these settings</button></p>
  </details>
</fieldset>`;

function portalFieldset() {
  return PORTAL_TPL.replace("PTCOLORS", PT_COLORS.map(([k, l]) =>
    '<label style="display:flex;align-items:center;gap:8px"><input type="color" id="pt-' + k + '" style="width:44px;height:28px;padding:0"> ' + l + "</label>").join(""));
}

function portalFill(p) {
  p = p || {};
  const g = (k) => document.getElementById("pt-" + k);
  PT_TEXT.forEach((k) => { if (g(k)) g(k).value = p[k] == null ? "" : p[k]; });
  PT_BOOL.forEach((k) => { if (g(k)) g(k).checked = !!p[k]; });
  PT_COLORS.forEach(([k]) => { if (g(k)) g(k).value = /^#[0-9a-f]{6}$/i.test(p[k] || "") ? p[k] : "#000000"; });
  if (g("width")) g("width").value = p.width || 860;
}

function portalRead() {
  const g = (k) => document.getElementById("pt-" + k);
  if (!g("banner")) return undefined;
  const o = {};
  PT_TEXT.forEach((k) => { o[k] = g(k).value; });
  PT_BOOL.forEach((k) => { o[k] = g(k).checked; });
  PT_COLORS.forEach(([k]) => { o[k] = g(k).value; });
  o.width = parseInt(g("width").value, 10) || 860;
  return o;
}

function portalWire(onChange) {
  const box = document.getElementById("pt-box");
  if (!box) return;
  portalFill(S.site.secure || S.secure_defaults);
  document.getElementById("pt-more").open = S.site.layout === "secure";
  box.querySelectorAll("input, textarea").forEach((i) => i.addEventListener(i.type === "checkbox" ? "change" : "input", onChange));
  document.getElementById("pt-reset").addEventListener("click", () => {
    if (!window.confirm("Put every Secure portal setting back to its default? Save settings afterwards to keep it.")) return;
    portalFill(S.secure_defaults);
    onChange();
  });
}

/* ---------- theme preview: show the picked theme before it is applied ---------- */
let themePick = false;

function themeCss(css) {
  const sel = document.getElementById("theme");
  if (!themePick || !sel) return css;
  const t = S.themes.find((x) => x.id === sel.value);
  if (!t) return css;
  const re = /:root\s*\{[^}]*\}/;
  return re.test(css) ? css.replace(re, () => t.block) : t.block + "\n\n" + css;
}

function themeCurrent(css) {
  const m = /:root\s*\{\s*\/\*\s*Theme:\s*(.+?)\s*\(([^)]+)\)/.exec(css || "");
  if (!m) return "";
  const t = S.themes.find((x) => x.label === m[1] && x.group === m[2]);
  return t ? t.id : "";
}

function themeWire() {
  const sel = document.getElementById("theme");
  themePick = false;
  const cur = themeCurrent(document.getElementById("css").value);
  if (cur) sel.value = cur;
  const note = document.createElement("span");
  note.className = "hint";
  note.id = "theme-note";
  document.getElementById("apply-theme").after(note);
  sel.addEventListener("change", () => {
    themePick = sel.value !== themeCurrent(document.getElementById("css").value);
    const t = S.themes.find((x) => x.id === sel.value);
    note.textContent = themePick && t ? "Previewing " + t.label + ". Apply theme to keep it." : "";
    renderPreview();
  });
}

function themeApplied() {
  themePick = false;
  const note = document.getElementById("theme-note");
  if (note) note.textContent = "";
}

function applyTheme() {
  const t = S.themes.find((x) => x.id === $("#theme").value);
  const ta = $("#css");
  if (!window.confirm("Replace the theme variables at the top of your CSS with \"" + t.label + "\"?\n\nEdits inside that top :root block are overwritten. Everything else stays.")) return;
  const re = /:root\s*\{[^}]*\}/;
  ta.value = re.test(ta.value) ? ta.value.replace(re, () => t.block) : t.block + "\n\n" + ta.value;
  themeApplied();
  markDirty();
}

function jumpTo(marker) {
  const ta = $("#css");
  const i = ta.value.indexOf(marker);
  if (i < 0) { toast("That section marker is not in your CSS any more.", "bad"); return; }
  const lh = parseFloat(getComputedStyle(ta).lineHeight) || 20;
  ta.focus();
  ta.setSelectionRange(i, i);
  ta.scrollTop = Math.max(0, (ta.value.slice(0, i).split("\n").length - 2) * lh);
}

const saveCss = oneSave(async () => {
  try { await api("PUT", "css", { css: $("#css").value }); setDirty(false); toast("Saved"); }
  catch (e) { toast(e.message, "bad"); }
});

/* ---------- images in the editor: upload and insert at the cursor ---------- */
let imgAt = null;

function isImageFile(f) { return /^image\//.test(f.type || "") || /\.(png|jpe?g|gif|webp|svg|avif)$/i.test(f.name || ""); }

function imageAlt(name) {
  const t = String(name || "").replace(/\.[^.]+$/, "").replace(/[-_]+/g, " ").replace(/[\[\]\\\r\n]/g, "").trim();
  return t || "image";
}

async function postFile(route, file) {
  const r = await fetch("/api/" + route + "?name=" + encodeURIComponent(file.name || "file"), { method: "POST", headers: { "X-Token": TOKEN }, body: file });
  let d = {};
  try { d = await r.json(); } catch (e) { /* not json */ }
  if (!r.ok) throw new Error(d.error || "Upload failed");
  return d;
}

// Inside a line of text the image goes inline, right at the cursor. On an empty line, or at the
// start or end of a line, it becomes its own paragraph so it is not glued to the text around it.
function imageSnippet(v, s, e, imgs) {
  const before = v.slice(0, s), after = v.slice(e);
  const lb = before.slice(before.lastIndexOf("\n") + 1), la = after.split("\n")[0];
  if (lb.trim() && la.trim()) return imgs.join(" ");
  let pre = "", post = "";
  if (lb.trim()) pre = "\n\n";
  else if (before.trim() && !/\n[ \t]*\n[ \t]*$/.test(before)) pre = "\n";
  if (la.trim()) post = "\n\n";
  else if (after.trim() && !/^[ \t]*\n[ \t]*\n/.test(after)) post = "\n";
  return pre + imgs.join("\n\n") + post;
}

function pickImages(ta) {
  imgAt = [ta.selectionStart, ta.selectionEnd];
  $("#img-file").click();
}

async function insertImages(ta, files) {
  const at = imgAt || [ta.selectionStart, ta.selectionEnd];
  imgAt = null;
  const list = [...files].filter(isImageFile);
  if (!list.length) { toast("Only image files can be inserted (png, jpg, gif, webp, svg, avif).", "bad"); return; }
  const out = [];
  for (const f of list) {
    try { const d = await postFile("upload", f); out.push("![" + imageAlt(f.name) + "](" + d.path + ")"); }
    catch (e) { toast(f.name + ": " + e.message, "bad"); }
  }
  if (!out.length) return;
  const len = ta.value.length, s = Math.min(at[0], len), e = Math.min(at[1], len);
  ta.focus();
  ta.setRangeText(imageSnippet(ta.value, s, e, out), s, e, "end");
  ta.dispatchEvent(new Event("input"));
  toast(out.length === 1 ? "Image uploaded and inserted at the cursor" : out.length + " images uploaded and inserted at the cursor");
}

function wireImages(ta) {
  const pick = $("#img-file");
  if (!pick) return;
  pick.multiple = true;
  pick.addEventListener("change", () => {
    const fs = [...pick.files];
    pick.value = "";
    if (fs.length) insertImages(ta, fs); else imgAt = null;
  });
  ta.addEventListener("paste", (ev) => {
    const cd = ev.clipboardData;
    if (!cd || [...cd.types].includes("text/plain")) return;
    const fs = [...cd.files].filter(isImageFile);
    if (!fs.length) return;
    ev.preventDefault();
    imgAt = null;
    insertImages(ta, fs);
  });
  ta.addEventListener("dragover", (ev) => {
    if (ev.dataTransfer && [...ev.dataTransfer.types].includes("Files")) { ev.preventDefault(); ev.dataTransfer.dropEffect = "copy"; }
  });
  ta.addEventListener("drop", (ev) => {
    const fs = [...((ev.dataTransfer && ev.dataTransfer.files) || [])];
    if (!fs.length) return;
    ev.preventDefault();
    imgAt = null;
    insertImages(ta, fs);
  });
}

/* ---------- logo and fonts settings ---------- */
const BR_PLACES = [["left", "Left of the site title"], ["right", "Right of the site title"], ["above", "Above the site title"],
  ["replace", "In place of the site title"], ["banner", "Banner across the top of the header"], ["none", "Not in the header"]];
const BR_ROLES = [["font_body", "Body text"], ["font_heading", "Headings and site title"], ["font_ui", "Menus, dates and small text"], ["font_mono", "Code"]];
const BR_WEIGHTS = [["100", "100 Thin"], ["200", "200 Extra light"], ["300", "300 Light"], ["400", "400 Regular"], ["500", "500 Medium"],
  ["600", "600 Semibold"], ["700", "700 Bold"], ["800", "800 Extra bold"], ["900", "900 Black"], ["100 900", "Variable, 100 to 900"]];
const BR_DEFAULTS = { logo: "", logo_alt: "", logo_place: "left", logo_height: 48, logo_footer: false, footer_height: 32, favicon: false,
  fonts: [], font_body: "", font_heading: "", font_ui: "", font_mono: "" };
let brFonts = [];
const BRAND_TPL = `
<style>#br-box{margin:18px 0 0;padding:10px 14px 14px;border:1px solid rgba(127,127,127,.4);border-radius:8px}#br-box legend{font-weight:600;padding:0 4px}#br-box>label:not(.field){display:block;margin:6px 0}#br-box .field{display:block;margin:10px 0}#br-box .br-row{display:flex;flex-wrap:wrap;gap:6px;align-items:center;margin:6px 0;padding:6px 0;border-bottom:1px solid rgba(127,127,127,.25)}#br-box .br-row>*{width:auto;flex:0 0 auto;margin:0}#br-box .br-row input[type=text]{flex:1 1 180px;min-width:0}#br-box .field>.hint{display:block}#br-box .br-file{font-size:12px;opacity:.75;flex:1 1 100%;word-break:break-all}#br-thumb{margin-top:8px;padding:8px;display:inline-block;border:1px dashed rgba(127,127,127,.5);border-radius:6px;background:repeating-conic-gradient(rgba(127,127,127,.18) 0 25%,transparent 0 50%) 0 0/16px 16px}#br-thumb img{display:block;max-height:72px;max-width:260px}#br-roles{display:grid;grid-template-columns:repeat(auto-fill,minmax(210px,1fr));gap:6px 14px}#br-roles .field{margin:4px 0}</style>
<fieldset id="br-box"><legend>Logo and fonts</legend>
  <div class="field"><span>Logo</span>
    <div style="display:flex;gap:6px;align-items:center"><input id="br-logo" style="flex:1" maxlength="400" placeholder="assets/logo.png or a full URL"><button type="button" id="br-logo-up">Upload logo</button><button type="button" id="br-logo-clear">Remove</button></div>
    <input type="file" id="br-logo-file" accept="image/*" hidden>
    <div id="br-thumb" hidden><img alt="Logo preview"></div>
  </div>
  <label class="field">Where it goes in the header <select id="br-logo_place"></select></label>
  <label class="field">Height in the header, in pixels <input type="number" id="br-logo_height" min="16" max="400" step="2" style="max-width:120px"><span class="hint">For the banner this is the tallest it gets; it shrinks to fit narrow screens.</span></label>
  <label class="field">Alt text <input id="br-logo_alt" maxlength="120" placeholder="Empty uses the site title"><span class="hint">Read out by screen readers when the logo stands in for the title, is the banner, or sits in the footer. Next to the title it is decoration.</span></label>
  <label><input type="checkbox" id="br-logo_footer"> Also show it in the footer</label>
  <label class="field">Height in the footer, in pixels <input type="number" id="br-footer_height" min="12" max="200" step="2" style="max-width:120px"></label>
  <label><input type="checkbox" id="br-favicon"> Use it as the browser tab icon (favicon)</label>
  <div class="field"><span>Fonts</span>
    <div id="br-fonts"></div>
    <p style="margin:6px 0"><button type="button" id="br-font-up">Upload font</button></p>
    <span class="hint">woff2, woff, ttf or otf, saved to assets/fonts. Upload one file per weight or style (Regular, Bold, Italic) and give them the same family name; the browser picks the right file. Removing a font from this list leaves its file in assets/fonts.</span>
    <input type="file" id="br-font-file" accept=".woff2,.woff,.ttf,.otf" multiple hidden>
  </div>
  <div id="br-roles"></div>
  <span class="hint">Theme font keeps what the theme sets. A pick here overrides the theme, so it stays when you change themes.</span>
</fieldset>`;

function brandFieldset() { return BRAND_TPL; }

function brEl(tag, props, text) {
  const e = document.createElement(tag);
  Object.entries(props || {}).forEach(([k, v]) => e.setAttribute(k, v));
  if (text != null) e.textContent = text;
  return e;
}

function brSrc(p) { return /^([a-z][a-z0-9+.-]*:|\/\/)/i.test(p) ? p : "/site/" + p.replace(/^\.?\//, ""); }

function brThumb() {
  const v = document.getElementById("br-logo").value.trim(), box = document.getElementById("br-thumb");
  box.hidden = !v;
  if (v) box.querySelector("img").src = brSrc(v);
}

function brFamilies() { return [...new Set(brFonts.map((f) => f.family).filter(Boolean))]; }

function brRoles(keep) {
  const box = document.getElementById("br-roles"), fams = brFamilies();
  box.innerHTML = "";
  BR_ROLES.forEach(([k, l]) => {
    const sel = brEl("select", { id: "br-" + k });
    sel.appendChild(new Option("Theme font", ""));
    fams.forEach((f) => sel.appendChild(new Option(f, f)));
    sel.value = fams.includes(keep[k]) ? keep[k] : "";
    sel.addEventListener("change", brChanged);
    const lab = brEl("label", { class: "field" });
    lab.append(l + " ", sel);
    box.appendChild(lab);
  });
}

function brRoleVals() {
  const o = {};
  BR_ROLES.forEach(([k]) => { const s = document.getElementById("br-" + k); o[k] = s ? s.value : ""; });
  return o;
}

let brOnChange = () => {};
function brChanged() { brOnChange(); }

function brFontRows() {
  const box = document.getElementById("br-fonts");
  box.innerHTML = "";
  if (!brFonts.length) { box.appendChild(brEl("p", { class: "hint", style: "margin:4px 0" }, "No fonts uploaded.")); return; }
  brFonts.forEach((f, i) => {
    const fam = brEl("input", { type: "text", maxlength: "60", value: f.family, "aria-label": "Font family name" });
    const wt = brEl("select", { "aria-label": "Weight" });
    BR_WEIGHTS.forEach(([v, l]) => wt.appendChild(new Option(l, v)));
    wt.value = f.weight;
    const st = brEl("select", { "aria-label": "Style" });
    st.appendChild(new Option("Normal", "normal"));
    st.appendChild(new Option("Italic", "italic"));
    st.value = f.style;
    const rm = brEl("button", { type: "button" }, "Remove");
    fam.addEventListener("change", () => {
      const before = brRoleVals(), old = f.family;
      f.family = fam.value.replace(/[^A-Za-z0-9 _.-]+/g, "").replace(/\s+/g, " ").trim().slice(0, 60) || old;
      fam.value = f.family;
      if (!brFonts.some((x) => x.family === old)) BR_ROLES.forEach(([k]) => { if (before[k] === old) before[k] = f.family; });
      brRoles(before);
      brChanged();
    });
    wt.addEventListener("change", () => { f.weight = wt.value; brChanged(); });
    st.addEventListener("change", () => { f.style = st.value; brChanged(); });
    rm.addEventListener("click", () => { const before = brRoleVals(); brFonts.splice(i, 1); brFontRows(); brRoles(before); brChanged(); });
    const row = brEl("div", { class: "br-row" });
    row.append(fam, wt, st, rm, brEl("span", { class: "br-file" }, f.file));
    box.appendChild(row);
  });
}

function brandFill(b) {
  b = Object.assign({}, BR_DEFAULTS, b || {});
  const g = (k) => document.getElementById("br-" + k);
  ["logo", "logo_alt", "logo_height", "footer_height"].forEach((k) => { g(k).value = b[k] == null ? "" : b[k]; });
  g("logo_place").value = b.logo_place;
  g("logo_footer").checked = !!b.logo_footer;
  g("favicon").checked = !!b.favicon;
  brFonts = (b.fonts || []).map((f) => Object.assign({}, f));
  brFontRows();
  brRoles(b);
  brThumb();
}

function brandRead() {
  const g = (k) => document.getElementById("br-" + k);
  if (!g("logo")) return undefined;
  return Object.assign({
    logo: g("logo").value.trim(), logo_alt: g("logo_alt").value, logo_place: g("logo_place").value,
    logo_height: parseInt(g("logo_height").value, 10) || 48, logo_footer: g("logo_footer").checked,
    footer_height: parseInt(g("footer_height").value, 10) || 32, favicon: g("favicon").checked,
    fonts: brFonts.map((f) => ({ file: f.file, family: f.family, weight: f.weight, style: f.style })),
  }, brRoleVals());
}

function brandWire(onChange) {
  const box = document.getElementById("br-box");
  if (!box) return;
  // sit near the top, right after the title and footer fields
  const foot = document.querySelector("#st-footer, #s-footer");
  const host = foot && foot.closest("fieldset");
  if (host && host !== box) host.after(box);
  else {
    const first = [...document.querySelectorAll("#left fieldset")].find((f) => !["br-box", "tx-box", "pt-box", "fr-box"].includes(f.id));
    if (first) first.before(box);
  }
  brOnChange = onChange;
  const g = (k) => document.getElementById("br-" + k);
  BR_PLACES.forEach(([v, l]) => g("logo_place").appendChild(new Option(l, v)));
  brandFill(S.site.brand);
  ["logo", "logo_alt", "logo_height", "footer_height"].forEach((k) => g(k).addEventListener("input", () => { if (k === "logo") brThumb(); onChange(); }));
  ["logo_place", "logo_footer", "favicon"].forEach((k) => g(k).addEventListener("change", onChange));
  g("logo-up").addEventListener("click", () => g("logo-file").click());
  g("logo-clear").addEventListener("click", () => { g("logo").value = ""; brThumb(); onChange(); });
  g("logo-file").addEventListener("change", async () => {
    const f = g("logo-file").files[0];
    g("logo-file").value = "";
    if (!f) return;
    try {
      const d = await postFile("upload", f);
      g("logo").value = d.path;
      brThumb();
      onChange();
      toast("Logo uploaded. Save settings to keep it.");
    } catch (e) { toast(e.message, "bad"); }
  });
  g("font-up").addEventListener("click", () => g("font-file").click());
  g("font-file").addEventListener("change", async () => {
    const files = [...g("font-file").files];
    g("font-file").value = "";
    if (!files.length) return;
    const before = brRoleVals();
    let added = 0;
    for (const f of files) {
      try { brFonts.push(await postFile("upload-font", f)); added += 1; } catch (e) { toast(f.name + ": " + e.message, "bad"); }
    }
    if (!added) return;
    const fams = brFamilies();
    if (!BR_ROLES.some(([k]) => before[k]) && fams.length === 1) { before.font_body = fams[0]; before.font_heading = fams[0]; }
    brFontRows();
    brRoles(before);
    onChange();
    toast((added === 1 ? "Font uploaded" : added + " fonts uploaded") + ". Pick where to use it, then save settings.");
  });
}

/* ---------- settings ---------- */
const BOOLS = ["dropcap", "wordcount", "reading_time", "updates", "rss", "sitemap", "noindex"];
function readSettings() {
  const o = {
    title: $("#st-title").value, tagline: $("#st-tagline").value, author: $("#st-author").value,
    description: $("#st-description").value, footer: $("#st-footer").value, lang: $("#st-lang").value,
    url: $("#st-url").value, wpm: parseInt($("#st-wpm").value, 10) || 240,
    prose: ($("input[name=st-prose]:checked") || { value: "indented" }).value,
    secure: portalRead(),
    frame: frameRead(),
    text: textRead(),
    brand: brandRead(),
  };
  BOOLS.forEach((k) => { o[k] = $("#st-" + k).checked; });
  return o;
}

async function openSettings() {
  view = { type: "settings" };
  $("#left").innerHTML = SET_TPL.replace("PORTALBOX", brandFieldset() + textFieldset() + portalFieldset() + frameFieldset());
  portalWire(markDirty);
  frameWire(markDirty);
  textWire(markDirty);
  brandWire(markDirty);
  const s = S.site;
  ["title", "tagline", "author", "description", "footer", "lang", "url", "wpm"].forEach((k) => { $("#st-" + k).value = s[k] || ""; });
  BOOLS.forEach((k) => { $("#st-" + k).checked = !!s[k]; });
  const r = $("input[name=st-prose][value=" + (s.prose || "indented") + "]");
  if (r) r.checked = true;
  const addr = () => { $("#st-rss-addr").textContent = (($("#st-url").value.trim().replace(/\/+$/, "")) || "your-site-url") + "/rss"; };
  addr();
  $$("#left input, #left textarea").forEach((i) => i.addEventListener(i.type === "checkbox" || i.type === "radio" ? "change" : "input", () => { addr(); markDirty(); }));
  $("#st-save").addEventListener("click", saveSettings);
  renderSide();
  renderPreview();
}

const saveSettings = oneSave(async () => {
  try { await api("PUT", "settings", readSettings()); setDirty(false); await refresh(); toast("Saved"); }
  catch (e) { toast(e.message, "bad"); }
});

/* ---------- top bar ---------- */
function themeLabel() {
  $("#b-theme").textContent = document.documentElement.getAttribute("data-theme") === "dark" ? "Light mode" : "Dark mode";
}

function toggleTheme() {
  const next = document.documentElement.getAttribute("data-theme") === "dark" ? "light" : "dark";
  document.documentElement.setAttribute("data-theme", next);
  try { localStorage.setItem("storygen-theme", next); } catch (e) { /* ignore */ }
  themeLabel();
}

async function rescan() {
  const r = await api("POST", "rescan");
  await refresh();
  const bits = [];
  if (r.stories_added) bits.push(r.stories_added + " story/stories added");
  if (r.chapters_added) bits.push(r.chapters_added + " chapter(s) added");
  if (r.chapters_removed) bits.push(r.chapters_removed + " chapter(s) removed because their file is gone");
  toast(bits.length ? bits.join(", ") : "No new files found. Site rebuilt.");
  schedulePreview();
}

async function act(name) {
  if (name === "theme") { toggleTheme(); return; }
  if (name === "quit") {
    if (!(await guard())) return;
    await api("POST", "quit");
    document.body.innerHTML = "<p style='padding:40px;font:16px system-ui'>StoryGen has stopped. You can close this tab.</p>";
    return;
  }
  await go(async () => {
    if (name === "new-story") await newStory();
    else if (name === "new-chapter") await openChapter(null, null, null);
    else if (name === "new-page") await newPage();
    else if (name === "home") await openHome();
    else if (name === "css") await openCss();
    else if (name === "settings") await openSettings();
    else if (name === "rescan") await rescan();
    else if (name === "publish") await openPublish();
    else if (name === "switch") await chooseFolder();
  });
}

/* ---------- folders ---------- */
async function openFolder(path, ok) {
  const r = await api("POST", "open", { path, confirm: !!ok });
  if (r.needs_confirm) {
    if (window.confirm(r.message)) return openFolder(path, true);
    return;
  }
  S = r.state;
  await boot();
}

async function chooseFolder(inputEl) {
  const r = await api("POST", "pick-folder");
  let path = r.path;
  if (!r.available) path = window.prompt("Folder path for your library", (S && S.folder) || (inputEl && inputEl.value) || "");
  if (!path) return;
  if (inputEl) inputEl.value = path;
  await openFolder(path, false);
}

function showWelcome() {
  $("#workspace").hidden = true;
  $("#welcome").hidden = false;
  $("#w-path").value = S.last || S.suggest || "";
  $("#w-browse").onclick = () => chooseFolder($("#w-path")).catch((e) => toast(e.message, "bad"));
  $("#w-open").onclick = () => openFolder($("#w-path").value, false).catch((e) => toast(e.message, "bad"));
}

async function boot() {
  $("#welcome").hidden = true;
  $("#workspace").hidden = false;
  setDirty(false);
  view = { type: "none" };
  renderTop();
  renderSide();
  await openHome();
}

$$("#top [data-act]").forEach((b) => b.addEventListener("click", () => act(b.dataset.act)));

document.addEventListener("keydown", (e) => {
  if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "s") {
    e.preventDefault();
    if (view.type === "home") saveHome();
    else if (view.type === "page") savePage();
    else if (view.type === "story") saveStory();
    else if (view.type === "chapter") saveChapter();
    else if (view.type === "css") saveCss();
    else if (view.type === "settings") saveSettings();
  }
});
window.addEventListener("beforeunload", (e) => { if (dirty) { e.preventDefault(); e.returnValue = ""; } });

themeLabel();

(async function init() {
  try {
    S = await api("GET", "state");
    if (!S.folder) showWelcome(); else await boot();
  } catch (e) { toast(e.message, "bad"); }
})();
</script>
</body>
</html>
'''


# ----------------------------------------------------------------------------
# Entry point
# ----------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description="StoryGen: local fiction site generator with a markdown editor and live preview.")
    ap.add_argument("folder", nargs="?", help="library folder to open (created if it does not exist)")
    ap.add_argument("--port", type=int, default=8767, help="port for the local editor (default 8767)")
    ap.add_argument("--no-browser", action="store_true", help="do not open a browser tab automatically")
    args = ap.parse_args()

    if args.folder:
        try:
            r = open_site(args.folder)
            if r.get("needs_confirm"):
                print("That folder has files StoryGen did not create. Open it from the editor to confirm.")
        except ApiError as e:
            print("Could not open folder:", e)
    else:
        last = last_folder()
        if last and (Path(last) / META_DIR / "config.json").exists():
            try:
                open_site(last)
            except Exception as e:  # noqa: BLE001
                print("Could not reopen the last library:", e)

    httpd = None
    for port in (args.port, 0):
        try:
            httpd = ThreadingHTTPServer(("127.0.0.1", port), Handler)
            break
        except (OSError, OverflowError):  # OverflowError: a port above 65535
            continue
    if httpd is None:
        sys.exit("Could not start the local server.")
    httpd.daemon_threads = True
    SERVER["httpd"] = httpd
    SERVER["port"] = httpd.server_address[1]
    url = "http://127.0.0.1:%d/" % SERVER["port"]
    print("StoryGen is running at %s (Ctrl+C to stop)" % url)
    if not args.no_browser:
        threading.Timer(0.4, lambda: webbrowser.open(url)).start()
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        httpd.server_close()


if __name__ == "__main__":
    main()
