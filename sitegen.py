#!/usr/bin/env python3
"""
SiteGen: a local static site generator with a markdown editor and live preview.

Run it:
    python3 sitegen.py                 opens the last site you used
    python3 sitegen.py ~/my-site       opens (or creates) a site in that folder
    python3 sitegen.py --help

It needs Python 3.8 or newer and nothing else (standard library only).
It starts a small web server on 127.0.0.1 and opens the editor in your browser.
The editor itself uses JavaScript. The sites it generates are HTML and CSS, except that pages in
the Sidebar, Secure portal and Framed layouts carry a few lines of inline script that remember
the "Collapse sidebar" / "Hide menu" choice between pages. The button itself is pure CSS.

Folder layout (inside the site folder you choose):
    index.html, about.html, ...     generated pages
    blog/index.html                 generated blog feed
    blog/posts/<slug>.html          generated published posts
    style.css                       your stylesheet (edited through "Edit CSS", never overwritten)
    assets/                         images you add from the editor
    .sitegen/                       your markdown sources, drafts and settings (this is what
                                    lets the app re-import the site when you open the folder)

Do not hand-edit the generated .html files, they are rewritten on every save.
Edit style.css freely (or through the editor), it is yours.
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

APP = "SiteGen"
META_DIR = ".sitegen"
TOKEN = secrets.token_urlsafe(24)
LOCK = threading.RLock()
CURRENT = {"site": None}
SERVER = {"httpd": None, "port": 0}
CONFIG_HOME = Path(os.environ.get("XDG_CONFIG_HOME") or (Path.home() / ".config")) / "sitegen"
RESERVED_SLUGS = {"index", "style", "assets", "blog", "post", "tag", "rss"}
IMG_EXT = {".png", ".jpg", ".jpeg", ".gif", ".webp", ".svg", ".avif"}
MAX_UPLOAD = 25 * 1024 * 1024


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


def apply_seo(target, d):
    """Copy the per-page/per-post SEO fields from a request dict onto a page or post record, with validation."""
    if "seo_title" in d:
        target["seo_title"] = str(d.get("seo_title") or "").strip()[:120]
    if "description" in d:
        target["description"] = str(d.get("description") or "").strip()[:320]
    if "image" in d:
        target["image"] = str(d.get("image") or "").strip()[:400]
    if "canonical" in d:
        c = str(d.get("canonical") or "").strip()[:400]
        if c and not re.match(r"^https?://", c, re.I):
            raise ApiError("A canonical URL must start with http:// or https://, or be left blank.")
        target["canonical"] = c
    if "noindex" in d:
        target["noindex"] = bool(d.get("noindex"))
    return target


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

# Every palette from SiteForge: the Site, Wiki and Reading groups. Values are the same ones
# SiteForge uses, so a palette looks the same in all four tools. This tool's own group keeps its
# short ids (the ones older versions used); the other groups keep SiteForge's ids.
# header-bg, sidebar-bg and the other sidebar colors are used by the Sidebar, Magazine and
# Landing layouts.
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
OWN_GROUP = 'Site'
GROUP_ORDER = [OWN_GROUP] + [g for g in ("Site", "Wiki", "Reading", "Retro") if g != OWN_GROUP]
VAR_ORDER = ['bg', 'bg-image', 'surface', 'surface-opacity', 'text', 'muted', 'accent', 'border', 'header-bg', 'header-text', 'sidebar-bg', 'sidebar-text', 'sidebar-active', 'code-bg', 'font-body', 'font-heading', 'font-ui', 'font-mono', 'base-size', 'line-height', 'max-width', 'radius', 'heading-weight', 'heading-transform', 'letter-spacing']
VAR_CONSTS = {}


def _theme_id(uid):
    return uid[len('site-'):] if uid.startswith('site-') else uid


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
  SiteGen stylesheet

  TOP:     global theme variables (colors, fonts, opacity, sizes). They apply to every page.
  MIDDLE:  base styles that use those variables.
  BOTTOM:  page specific rules. Every page has its own body class, so a rule
           under it only affects that page.

  Tip: "surface-opacity" controls how see-through the content panel and header are.
       "bg-image" takes a value like url(assets/background.jpg).
*/

/* ============ GLOBAL THEME (every page) ============ */
"""

BASE_CSS = """
/* ============ GLOBAL BASE STYLES (every page) ============ */
*, *::before, *::after { box-sizing: border-box; }
html { font-size: var(--base-size); -webkit-text-size-adjust: 100%; }
body {
  margin: 0;
  background-color: var(--bg);
  background-image: var(--bg-image);
  background-size: cover;
  background-attachment: fixed;
  color: var(--text);
  font-family: var(--font-body);
  line-height: var(--line-height);
}
a { color: var(--accent); text-underline-offset: 0.18em; }
a:hover { text-decoration-thickness: 2px; }
a:focus-visible { outline: 2px solid var(--accent); outline-offset: 2px; }
.wrap { max-width: var(--max-width); margin: 0 auto; padding: 0 1.25rem; }
.skip { position: absolute; left: -9999px; }
.skip:focus { left: 1rem; top: 1rem; z-index: 10; padding: 0.5rem 0.75rem; background: var(--surface); }

.site-header {
  background: var(--surface);
  background: color-mix(in srgb, var(--surface) calc(var(--surface-opacity) * 100%), transparent);
  border-bottom: 1px solid var(--border);
}
.site-header .wrap {
  display: flex; flex-wrap: wrap; align-items: baseline; justify-content: space-between;
  gap: 0.5rem 2rem; padding-top: 1rem; padding-bottom: 1rem;
}
.site-title {
  font-family: var(--font-heading); font-weight: var(--heading-weight); font-size: 1.35rem;
  text-transform: var(--heading-transform); letter-spacing: var(--letter-spacing);
  color: var(--text); text-decoration: none;
}
.tagline { margin: 0.15rem 0 0; color: var(--muted); font-size: 0.9rem; }
.site-nav ul { list-style: none; margin: 0; padding: 0; display: flex; flex-wrap: wrap; gap: 0.25rem 1.25rem; }
.site-nav a { color: var(--text); text-decoration: none; padding: 0.2rem 0; border-bottom: 2px solid transparent; }
.site-nav a:hover { border-bottom-color: var(--border); }
.site-nav a[aria-current="page"], .site-nav a.active { color: var(--accent); border-bottom-color: var(--accent); }

main.wrap { padding-top: 2rem; padding-bottom: 3rem; }
.content {
  background: var(--surface);
  background: color-mix(in srgb, var(--surface) calc(var(--surface-opacity) * 100%), transparent);
  border: 1px solid var(--border);
  border-radius: var(--radius);
  padding: 2rem clamp(1rem, 4vw, 2.5rem);
}
.content h1, .content h2, .content h3, .content h4, .content h5, .content h6 {
  font-family: var(--font-heading); font-weight: var(--heading-weight);
  text-transform: var(--heading-transform); letter-spacing: var(--letter-spacing); line-height: 1.2;
}
.content h1 { font-size: 2rem; margin: 0 0 1rem; }
.content h2 { font-size: 1.5rem; margin: 2rem 0 0.75rem; }
.content h3 { font-size: 1.2rem; margin: 1.5rem 0 0.5rem; }
.content h4, .content h5, .content h6 { font-size: 1rem; margin: 1.25rem 0 0.5rem; }
.content > :last-child { margin-bottom: 0; }
.content p, .content ul, .content ol { margin: 0 0 1rem; }
.content img, .content video, .content iframe { max-width: 100%; height: auto; border-radius: calc(var(--radius) / 2); }
.content blockquote { margin: 1rem 0; padding: 0.1rem 1rem; border-left: 3px solid var(--accent); color: var(--muted); }
.content code {
  font-family: var(--font-mono); font-size: 0.9em; padding: 0.1em 0.35em;
  background: color-mix(in srgb, var(--text) 9%, transparent); border-radius: calc(var(--radius) / 2);
}
.content pre {
  overflow-x: auto; margin: 0 0 1rem; padding: 1rem; line-height: 1.5;
  background: color-mix(in srgb, var(--text) 7%, transparent);
  border: 1px solid var(--border); border-radius: var(--radius);
}
.content pre code { padding: 0; background: none; }
.table-wrap { overflow-x: auto; margin: 0 0 1rem; }
.content table { border-collapse: collapse; min-width: 100%; }
.content th, .content td { border: 1px solid var(--border); padding: 0.4rem 0.7rem; text-align: left; }
.content hr { border: 0; border-top: 1px solid var(--border); margin: 2rem 0; }
.task-item { list-style: none; margin-left: -1.25rem; }
.task-item input { margin-right: 0.5rem; }

.post-list { list-style: none; margin: 2rem 0 0; padding: 0; }
.post-item { padding: 1.25rem 0; border-top: 1px solid var(--border); }
.post-item:first-child { border-top: 0; padding-top: 0; }
.post-item h2 { margin: 0 0 0.25rem; font-size: 1.35rem; }
.post-item h2 a { color: var(--text); text-decoration: none; }
.post-item h2 a:hover { color: var(--accent); }
.post-meta { margin: 0 0 0.5rem; color: var(--muted); font-size: 0.9rem; }
.post-summary { margin: 0; }
.post-back { margin: 2rem 0 0; }

.site-footer { border-top: 1px solid var(--border); color: var(--muted); font-size: 0.9rem; }
.site-footer .wrap { padding-top: 1.25rem; padding-bottom: 2rem; }
.site-footer p { margin: 0; }
"""

TAG_CSS = """
/* ============ TAGS AND FEED LINKS ============ */
.content .post-tags { list-style: none; margin: 0 0 0.6rem; padding: 0; display: flex; flex-wrap: wrap; gap: 0.35rem; font-size: 0.8rem; }
.post-tags a { display: inline-block; padding: 0 0.6rem; color: var(--muted); border: 1px solid var(--border); border-radius: 99px; text-decoration: none; }
.post-tags a:hover { color: var(--accent); border-color: var(--accent); }
.feed-links, .tag-back { margin: 0 0 1rem; font-size: 0.9rem; }
"""

PAGE_MARK = "/* ============ PAGE SPECIFIC RULES (one section per page) ============ */"
PAGE_HELP = """/*
  Home page:            body.page-index
  Blog feed:            body.page-blog
  Every blog post:      body.page-post
  Every tag page:       body.page-tag   (one tag: body.tag-your-tag)
  One specific post:    body.post-your-post-slug
  Any other page:       body.page-your-page-slug
  Example: body.page-about .content { max-width: 30rem; }
*/
"""


def css_stub(slug, title):
    return "\n/* --- %s (body.page-%s) --- */\nbody.page-%s {\n}\n" % (title, slug, slug)


def default_css(theme="clean"):
    return (
        CSS_HEADER + root_block(theme) + "\n" + BASE_CSS + TAG_CSS + "\n" + PAGE_MARK + "\n" + PAGE_HELP
        + css_stub("index", "Home") + css_stub("post", "All blog posts") + css_stub("tag", "All tag pages")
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

_MENU_OPEN = "html:where(:not(:has(#menu-collapse:checked)))"


def page_scripts(side, html=""):
    """The very top of <body>: the Hide menu checkbox when the page has a side menu, then NAV_JS."""
    out = COLLAPSE_INPUT + "\n" if side else ""
    if side or "data-drop" in html:
        out += NAV_JS + "\n"
    return out


SITEGEN_COLLAPSE_CSS = COLLAPSE_BASE_CSS + """
/* Sidebar layout: "Collapse sidebar" turns the column back into the Classic header on top */
@media (min-width: 900px) {
  body.layout-sidebar .collapse-button { display: inline-flex; }
}
"""


# ----------------------------------------------------------------------------
# Layouts
#
# A layout changes how the site is put together: where the title and menu sit, whether pages
# sit in a panel, and how the blog feed is shown (a list, cards with images, or a dated archive).
# The theme in style.css still sets colors and fonts, so any theme works with any layout.
#
# The layout's rules go to layout.css, which SiteGen rewrites on every build. Pages load it
# before style.css. Every rule starts with body.layout-NAME, which outranks the base styles in
# style.css, while a rule you write in style.css with the same weight still wins because it
# loads later.
# ----------------------------------------------------------------------------

def _cards_css(L):
    return """
/* blog feed as cards */
{L} .post-list.cards {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(16rem, 1fr)); gap: 1.5rem; margin: 1.5rem 0 0; }}
{L} .post-list.cards .post-item {{
  display: flex; flex-direction: column; margin: 0; padding: 0; overflow: hidden;
  border: 1px solid var(--border); border-radius: var(--radius); background: var(--surface);
  background: color-mix(in srgb, var(--surface) calc(var(--surface-opacity, 1) * 100%), transparent);
}}
{L} .post-list.cards .post-item:not(.has-thumb) {{ border-top: 4px solid var(--accent); }}
{L} .post-thumb {{ display: block; overflow: hidden; background: var(--code-bg, var(--border)); }}
{L} .post-thumb img {{ display: block; width: 100%; aspect-ratio: 16 / 9; object-fit: cover; transition: transform 0.3s; }}
{L} .post-item:hover .post-thumb img {{ transform: scale(1.03); }}
{L} .post-body {{ display: flex; flex-direction: column; flex: 1; padding: 1.1rem 1.25rem 1.3rem; }}
{L} .post-list.cards .post-item h2 {{ font-size: 1.2rem; line-height: 1.25; margin: 0 0 0.35rem; }}
{L} .post-list.cards .post-summary {{ color: var(--muted); font-size: 0.95rem; }}
{L} .content .post-list.cards .post-tags {{ margin: 0 0 0.5rem; }}
{L} .post-feature {{ grid-column: 1 / -1; }}
@media (min-width: 760px) {{
  {L} .post-list.cards .post-feature.has-thumb {{ flex-direction: row; }}
  {L} .post-feature.has-thumb .post-thumb {{ position: relative; flex: 1.35 1 0; min-height: 17rem; }}
  {L} .post-feature.has-thumb .post-thumb img {{ position: absolute; inset: 0; height: 100%; aspect-ratio: auto; }}
  {L} .post-feature .post-body {{ flex: 1 1 0; justify-content: center; padding: 2rem 2.25rem; }}
  {L} .post-list.cards .post-feature h2 {{ font-size: 2rem; }}
  {L} .post-feature .post-summary {{ font-size: 1.05rem; }}
}}

/* post page: the post's image across the top of the panel */
{L}.page-post .content.post {{ overflow: hidden; }}
{L} .post-hero {{ margin: calc(-1 * var(--pad-y)) calc(-1 * var(--pad-x)) 2rem; }}
{L} .post-hero img {{ display: block; width: 100%; max-height: 28rem; object-fit: cover; }}
""".format(L=L)


LAYOUT_SIDEBAR_CSS = """
/* Sidebar: title, tagline and menu in a column on the left. Every rule waits on the menu not being
   collapsed (html:where(...) adds no weight), so collapsing falls back to the Classic header. */
@media (min-width: 900px) {
  MENU_OPEN body.layout-sidebar { display: grid; grid-template-columns: minmax(14rem, 18rem) minmax(0, 1fr); grid-template-rows: 1fr auto; min-height: 100vh; }
  MENU_OPEN body.layout-sidebar .site-header {
    grid-column: 1; grid-row: 1 / span 2; position: sticky; top: 0; height: 100vh; overflow-y: auto;
    background: var(--sidebar-bg, var(--surface)); color: var(--sidebar-text, var(--text));
    border-bottom: 0; border-right: 1px solid var(--border);
  }
  MENU_OPEN body.layout-sidebar .site-header .wrap { flex-direction: column; flex-wrap: nowrap; align-items: stretch; gap: 2.25rem; max-width: none; padding: 2.75rem 1.5rem 2rem; }
  MENU_OPEN body.layout-sidebar .site-title { display: block; font-size: 1.65rem; line-height: 1.15; color: var(--sidebar-text, var(--text)); }
  MENU_OPEN body.layout-sidebar .tagline { margin-top: 0.6rem; line-height: 1.45; }
  MENU_OPEN body.layout-sidebar .site-nav ul { flex-direction: column; flex-wrap: nowrap; gap: 0.15rem; }
  MENU_OPEN body.layout-sidebar .site-nav a {
    display: block; padding: 0.4rem 0.75rem; color: var(--sidebar-text, var(--text));
    border-bottom: 0; border-left: 3px solid transparent; border-radius: 0 var(--radius) var(--radius) 0;
  }
  MENU_OPEN body.layout-sidebar .site-nav a:hover { background: var(--sidebar-active, var(--border)); }
  MENU_OPEN body.layout-sidebar .site-nav a[aria-current="page"], MENU_OPEN body.layout-sidebar .site-nav a.active {
    color: var(--accent); border-left-color: var(--accent); background: var(--sidebar-active, transparent);
  }
  MENU_OPEN body.layout-sidebar main.wrap { grid-column: 2; grid-row: 1; width: 100%; max-width: calc(var(--max-width) + 4rem); padding-top: 3rem; }
  MENU_OPEN body.layout-sidebar .site-footer { grid-column: 2; grid-row: 2; }
  MENU_OPEN body.layout-sidebar .site-footer .wrap { max-width: calc(var(--max-width) + 4rem); }
}
""".replace("MENU_OPEN", _MENU_OPEN)

LAYOUT_MAGAZINE_CSS = """
/* Magazine: big centered masthead, a ruled menu bar, a wide page and a card grid feed */
body.layout-magazine .site-header { background: var(--header-bg, var(--surface)); border-bottom: 0; }
body.layout-magazine .site-header .wrap {
  max-width: calc(var(--max-width) + 22rem); flex-direction: column; align-items: center; text-align: center;
  gap: 0; padding: 2.5rem 1.25rem 0;
}
body.layout-magazine .brand { margin-bottom: 1.5rem; }
body.layout-magazine .site-title { font-size: clamp(2.1rem, 6vw, 3.6rem); line-height: 1.05; color: var(--header-text, var(--text)); }
body.layout-magazine .tagline { margin-top: 0.6rem; font-size: 1rem; font-style: italic; }
body.layout-magazine .site-nav { width: 100%; border-top: 3px double var(--border); border-bottom: 1px solid var(--border); }
body.layout-magazine .site-nav ul {
  justify-content: center; gap: 0.25rem 2.25rem; padding: 0.7rem 0;
  font-family: var(--font-ui, var(--font-body)); font-size: 0.78rem; font-weight: 600; letter-spacing: 0.12em; text-transform: uppercase;
}
body.layout-magazine .site-nav a { color: var(--header-text, var(--text)); }
body.layout-magazine main.wrap { max-width: calc(var(--max-width) + 22rem); padding-top: 2.5rem; }
body.layout-magazine .content { --pad-y: 2.25rem; --pad-x: clamp(1.1rem, 4vw, 3rem); max-width: calc(var(--max-width) + 4rem); margin: 0 auto; padding: var(--pad-y) var(--pad-x); }
body.layout-magazine.page-blog .content, body.layout-magazine.page-tag .content { max-width: none; padding: 0; background: none; border: 0; }
body.layout-magazine.page-blog .page-title, body.layout-magazine.page-tag .page-title { text-align: center; font-size: 1rem; letter-spacing: 0.2em; text-transform: uppercase; color: var(--muted); }
body.layout-magazine.page-blog .content > p, body.layout-magazine .tag-back { text-align: center; }
body.layout-magazine.page-post .page-title { text-align: center; font-size: clamp(2rem, 5vw, 3rem); line-height: 1.1; }
body.layout-magazine.page-post .post > .post-meta { text-align: center; }
body.layout-magazine.page-post .post > .post-tags { justify-content: center; }
body.layout-magazine .site-footer { text-align: center; border-top: 3px double var(--border); }
body.layout-magazine .site-footer .wrap { max-width: calc(var(--max-width) + 22rem); }
""" + _cards_css("body.layout-magazine")

LAYOUT_JOURNAL_CSS = """
/* Journal: no panels, a narrow column, a small header and the blog as a dated archive */
body.layout-journal .site-header { background: none; border-bottom: 0; }
body.layout-journal .wrap { max-width: min(var(--max-width), 40rem); }
body.layout-journal .site-header .wrap {
  align-items: baseline; padding-top: 3.25rem; padding-bottom: 0.8rem;
  background: linear-gradient(var(--text), var(--text)) center bottom / calc(100% - 2.5rem) 1px no-repeat;
}
body.layout-journal .site-title { font-size: 1rem; letter-spacing: 0.2em; text-transform: uppercase; }
body.layout-journal .tagline { font-size: 0.85rem; }
body.layout-journal .site-nav { font-size: 0.88rem; }
body.layout-journal .site-nav a { color: var(--muted); border-bottom: 0; }
body.layout-journal .site-nav a:hover { color: var(--text); }
body.layout-journal .site-nav a[aria-current="page"], body.layout-journal .site-nav a.active { color: var(--text); }
body.layout-journal main.wrap { padding-top: 3rem; padding-bottom: 4rem; }
body.layout-journal .content { padding: 0; background: none; border: 0; border-radius: 0; }
body.layout-journal .content h1.page-title { font-size: clamp(1.9rem, 5vw, 2.6rem); line-height: 1.1; margin-bottom: 1.5rem; }
body.layout-journal .content blockquote { border-left: 0; padding: 0 0 0 1.5rem; font-style: italic; }
body.layout-journal.page-post .post > .post-meta { margin-top: -0.75rem; margin-bottom: 2rem; }
body.layout-journal .post-year { margin: 2.5rem 0 0; }
body.layout-journal .post-year:first-of-type { margin-top: 1rem; }
body.layout-journal .content .post-year > h2 {
  margin: 0 0 0.4rem; padding-bottom: 0.3rem; border-bottom: 1px solid var(--border);
  font-size: 0.8rem; letter-spacing: 0.2em; color: var(--muted);
}
body.layout-journal .post-list.archive { margin: 0; }
body.layout-journal .post-list.archive .post-item {
  display: grid; grid-template-columns: 4.5rem minmax(0, 1fr); column-gap: 1rem; align-items: baseline;
  padding: 0.4rem 0; border-top: 0;
}
body.layout-journal .post-list.archive .post-meta { grid-column: 1; grid-row: 1; margin: 0; font-size: 0.85rem; font-variant-numeric: tabular-nums; }
body.layout-journal .post-list.archive .post-item h2 { grid-column: 2; grid-row: 1; margin: 0; font-size: 1.05rem; font-weight: 600; }
body.layout-journal .post-list.archive .post-tags { grid-column: 2; margin: 0.2rem 0 0; }
body.layout-journal .post-list.archive .post-summary { display: none; }
body.layout-journal .site-footer { border-top: 0; text-align: center; }
body.layout-journal .site-footer .wrap { padding-bottom: 3rem; }
"""

LAYOUT_LANDING_CSS = """
/* Landing: a tinted hero band with a large title, the menu on top and raised panels below */
body.layout-landing .site-header {
  background: linear-gradient(165deg, color-mix(in srgb, var(--accent) 24%, var(--bg)) 0%, var(--bg) 100%);
  border-bottom: 0;
}
body.layout-landing .site-header .wrap {
  max-width: calc(var(--max-width) + 16rem); flex-direction: column; align-items: center; text-align: center;
  gap: 0; padding: 1rem 1.25rem 4.5rem;
}
body.layout-landing .site-nav { order: -1; width: 100%; margin-bottom: 2.75rem; }
body.layout-landing .site-nav ul { justify-content: flex-end; gap: 0.35rem; }
body.layout-landing .site-nav a { display: block; padding: 0.35rem 0.95rem; border: 1px solid transparent; border-radius: 99px; color: var(--text); }
body.layout-landing .site-nav a:hover { border-color: var(--border); }
body.layout-landing .site-nav a[aria-current="page"], body.layout-landing .site-nav a.active { background: var(--accent); color: var(--bg); border-color: var(--accent); }
body.layout-landing .site-title { font-size: clamp(2.2rem, 7vw, 4rem); line-height: 1.05; }
body.layout-landing .tagline { max-width: 34rem; margin: 0.9rem auto 0; font-size: 1.15rem; }
body.layout-landing.page-index .site-header .wrap { padding-bottom: 7rem; }
body.layout-landing.page-index .brand { padding-top: 2rem; }
body.layout-landing main.wrap { max-width: calc(var(--max-width) + 8rem); margin-top: -3rem; padding-top: 0; }
body.layout-landing.page-index main.wrap { margin-top: -5rem; }
body.layout-landing .content {
  --pad-y: 2.5rem; --pad-x: clamp(1.25rem, 5vw, 3.5rem); padding: var(--pad-y) var(--pad-x);
  border-radius: calc(var(--radius) * 2); box-shadow: 0 24px 60px -28px rgba(0, 0, 0, 0.45);
}
body.layout-landing .post-list.cards .post-item { background: var(--bg); }
body.layout-landing .site-footer { border-top: 0; text-align: center; }
body.layout-landing .site-footer .wrap { padding-top: 2.5rem; padding-bottom: 3rem; }
""" + _cards_css("body.layout-landing")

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
.site-title.logo-above { display: inline-block; }
.site-title.logo-above .site-logo { display: inline-block; vertical-align: top; }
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
/* SiteGen pages inside the Secure portal frame */
body.layout-secure .pt-main > main.wrap { max-width: none; margin: 0; padding: 0; }
body.layout-secure .pt-main .content {
  --pad-y: 0px; --pad-x: 0px; max-width: none; margin: 0; padding: 0; background: none; border: 0; border-radius: 0; box-shadow: none;
}
"""

# feed: "list" (the classic list), "cards" (a grid of cards, with the post image when it has one),
# "archive" (one line per post, grouped by year). feature: the newest post spans the whole row.
# hero: a post page shows its image across the top.
LAYOUTS = {
    "classic": {"label": "Classic", "feed": "list", "css": "",
                "desc": "A header bar with the menu on the right and every page in a panel. This is how SiteGen has always looked."},
    "sidebar": {"label": "Sidebar", "feed": "list", "css": LAYOUT_SIDEBAR_CSS,
                "desc": "The title, tagline and menu sit in a column on the left that stays put while you scroll."},
    "magazine": {"label": "Magazine", "feed": "cards", "feature": True, "hero": True, "css": LAYOUT_MAGAZINE_CSS,
                 "desc": "A big centered masthead over a ruled menu bar. The blog is a grid of cards with the newest post featured, using each post's image."},
    "journal": {"label": "Journal", "feed": "archive", "css": LAYOUT_JOURNAL_CSS,
                "desc": "No boxes, a narrow column and a small header. The blog is a dated archive grouped by year."},
    "landing": {"label": "Landing", "feed": "cards", "hero": True, "css": LAYOUT_LANDING_CSS,
                "desc": "A tinted hero with a large title and the menu on top. Pages sit in raised panels and the blog uses cards."},
    "secure": {"label": "Secure portal", "feed": "list", "css": PORTAL_CSS + SECURE_TOOL_CSS, "desc": PORTAL_DESC},
    "frame": {"label": "Framed", "feed": "list", "css": FRAME_CSS + SECURE_TOOL_CSS.replace("layout-secure", "layout-frame"),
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
        "  Your own rules go in style.css, which loads after this file and wins any tie.\n*/\n%s"
        % (APP, lay["label"], (lay["css"] or "\n/* Classic needs no extra rules: style.css already describes it. */\n")
           + SITEGEN_COLLAPSE_CSS)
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


def card_image(url, prefix):
    """A post image as a usable src for the feed, or "" when it is missing or not a web or site path."""
    url = str(url or "").strip()
    if not url:
        return ""
    if _SCHEME.match(url):
        return url if re.match(r"^https?://", url, re.I) else ""
    out = fix_url(url, prefix)
    return "" if out == "#" else out


# ----------------------------------------------------------------------------
# Seed content
# ----------------------------------------------------------------------------

HOME_MD = "Welcome. Edit this page on the left and the preview updates as you type.\n"

ABOUT_MD = """Hi, I'm [your name]. Write a few lines here about who you are and what this site covers.

## What you will find here

Describe the topics you write about or the work you do.

## Get in touch

Add an email address or a link to your profile.
"""

PRIVACY_MD = """Last updated: [DATE]

This page explains what information [SITE] collects when you visit and what happens to it.

## What this site collects

This site is a static website. It does not set cookies, does not run analytics or tracking scripts, and does not ask you to create an account.

## Server logs

The site is hosted by [your hosting provider]. Web hosts commonly keep standard server logs that include IP addresses, browser details, the pages requested and the time of each request. Edit this section to describe what your host actually does.

## Links and embedded content

Pages may link to other websites. Those sites have their own privacy practices and are outside my control.

## Contact

Questions about this policy can be sent to [your email address].

## Changes

If this policy changes, the date at the top of this page will be updated.
"""


# ----------------------------------------------------------------------------
# Site model
# ----------------------------------------------------------------------------

def default_cfg(title):
    return {
        "version": 1,
        "site": {
            "title": title or "My site",
            "tagline": "",
            "footer": "&copy; {year} {title}",
            "author": "",
            "lang": "en",
            "url": "",
            "rss": False,
            "description": "",
            "image": "",
            "twitter": "",
            "noindex": False,
            "sitemap": False,
            "layout": DEFAULT_LAYOUT,
        },
        "pages": [{"slug": "index", "title": "Home", "kind": "home", "show_title": False}],
        "posts": [],
        "nav": [{"type": "page", "slug": "index", "label": "Home", "visible": True}],
    }


def page_file(page):
    if page["kind"] == "home":
        return "index.html"
    if page["kind"] == "blog":
        return "blog/index.html"
    return page["slug"] + ".html"


def page_prefix(page):
    return "../" if page["kind"] == "blog" else ""


def post_file(slug):
    return "blog/posts/%s.html" % slug


def find_page(cfg, slug):
    return next((p for p in cfg["pages"] if p["slug"] == slug), None)


def published_posts(cfg):
    posts = [p for p in cfg["posts"] if p.get("status") == "published"]
    posts.sort(key=lambda p: (p.get("date", ""), p.get("published_at", "")), reverse=True)
    return posts


def clean_tags(raw, strict=False, known=None):
    """Normalise a list (or comma separated string) of tags. Tags with the same slug are merged,
    and a spelling already used on another post wins so the display name stays consistent."""
    if isinstance(raw, str):
        raw = raw.split(",")
    known = known or {}
    out, seen = [], set()
    for t in raw if isinstance(raw, list) else []:
        t = re.sub(r"\s+", " ", str(t)).strip()[:40]
        if not t:
            continue
        slug = slugify(t)
        if not slug:
            if strict:
                raise ApiError('The tag "%s" needs at least one letter or number.' % t)
            continue
        if slug in seen:
            continue
        seen.add(slug)
        out.append(known.get(slug, t))
    return out[:12]


def tags_html(tags, href_prefix):
    pairs = [(t, slugify(t)) for t in tags]
    pairs = [(t, s) for t, s in pairs if s]
    if not pairs:
        return ""
    items = "".join('<li><a href="%s%s.html">%s</a></li>' % (href_prefix, attr(s), esc(t)) for t, s in pairs)
    return '<ul class="post-tags" aria-label="Tags">%s</ul>\n' % items


def tag_map(cfg):
    """tag slug -> {"name": display name, "posts": [published posts, newest first]}"""
    out = {}
    for p in published_posts(cfg):
        for t in p.get("tags", []):
            s = slugify(t)
            if s:
                out.setdefault(s, {"name": t, "posts": []})
                if p not in out[s]["posts"]:
                    out[s]["posts"].append(p)
    return out


def write_if_changed(path, text):
    if path.is_file() and read_text(path) == text:
        return
    write_text(path, text)


class Site:
    def __init__(self, root):
        self.root = root
        self.meta = root / META_DIR
        self.cfg = None

    # ---- paths
    def page_md(self, slug):
        return self.meta / "pages" / (slug + ".md")

    def p_draft(self, slug):
        return self.meta / "drafts" / (slug + ".md")

    def p_post(self, slug):
        return self.meta / "posts" / (slug + ".md")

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
            self.cfg = default_cfg(re.sub(r"[-_]+", " ", self.root.name).strip().title())
            write_text(self.page_md("index"), HOME_MD)
        (self.root / "assets").mkdir(parents=True, exist_ok=True)
        if not self.css_path().exists():
            write_text(self.css_path(), default_css("clean"))
        self.upgrade_css()
        self.normalize()
        self.save_cfg()
        self.build()

    def upgrade_css(self):
        """Add the tag styles to a SiteGen stylesheet that predates them."""
        css = read_text(self.css_path())
        if ".post-tags" in css or "SiteGen stylesheet" not in css:
            return
        if PAGE_MARK in css:
            css = css.replace(PAGE_MARK, TAG_CSS.strip("\n") + "\n\n" + PAGE_MARK, 1)
        else:
            css = css.rstrip("\n") + "\n" + TAG_CSS
        write_text(self.css_path(), css)

    undo = None  # the settings as they were before the request being handled, until something is saved

    def save_cfg(self):
        self.undo = None
        write_text(self.meta / "config.json", json.dumps(self.cfg, indent=2, ensure_ascii=False) + "\n")

    def normalize(self):
        c = self.cfg
        d = default_cfg("")
        c.setdefault("site", {})
        for k, v in d["site"].items():
            c["site"].setdefault(k, v)
        c["site"]["secure"] = clean_portal(c["site"].get("secure"))
        c["site"]["frame"] = clean_frame(c["site"].get("frame"))
        c["site"]["text"] = clean_text(c["site"].get("text"))
        c.setdefault("pages", [])
        c.setdefault("posts", [])
        c.setdefault("nav", [])
        if not find_page(c, "index"):
            c["pages"].insert(0, d["pages"][0])
            if not self.page_md("index").exists():
                write_text(self.page_md("index"), HOME_MD)
        for p in c["pages"]:
            p.setdefault("kind", "page")
            p.setdefault("show_title", p["kind"] != "home")
        slugs = {p["slug"] for p in c["pages"]}
        nav = [n for n in c["nav"] if n.get("type") == "link" or n.get("slug") in slugs]
        have = {n["slug"] for n in nav if n.get("type") == "page"}
        for p in c["pages"]:
            if p["slug"] not in have:
                nav.append({"type": "page", "slug": p["slug"], "label": p["title"], "visible": True})
        c["nav"] = nav

    def state(self):
        c = self.cfg
        return {
            "folder": str(self.root),
            "site": c["site"],
            "secure_defaults": PORTAL_DEFAULTS,
            "frame_defaults": FRAME_DEFAULTS,
            "pages": c["pages"],
            "posts": c["posts"],
            "nav": c["nav"],
            "themes": theme_list(),
            "layouts": layout_list(),
        }

    # ---- rendering
    def read_post_md(self, slug):
        text = read_text(self.p_post(slug))
        return text if text else read_text(self.p_draft(slug))

    def nav_html(self, cfg, prefix, current, exact=True):
        items = []
        for n in cfg["nav"]:
            if not n.get("visible", True):
                continue
            cur = ""
            if n["type"] == "page":
                pg = find_page(cfg, n["slug"])
                if not pg:
                    continue
                href = prefix + page_file(pg)
                label = n.get("label") or pg["title"]
                if pg["slug"] == current:
                    cur = ' aria-current="page"' if exact else ' class="active"'
            else:
                href = fix_url(n.get("url", ""), prefix)
                label = n.get("label") or n.get("url", "")
            items.append('<li><a href="%s"%s>%s</a></li>' % (attr(href), cur, esc(label)))
        return "\n".join(items)

    @staticmethod
    def _title_pair(site, short, seo_title, is_home=False):
        """Return (browser title, social/OG title). The browser title adds the site name; the social title stays short."""
        st = site["title"]
        social = st if is_home else (short or st)
        if seo_title:
            full = seo_title
        elif is_home or not short or short == st:
            full = st
        else:
            full = "%s | %s" % (short, st)
        return full, social

    def _seo_dict(self, cfg, *, short_title, description, rel, seo_title="", canonical_override="",
                  image_override="", noindex=False, og_type="website", published="", tags=None, is_home=False):
        """Resolve every SEO value a page needs into one dict, applying site-wide fallbacks and building absolute URLs."""
        site = cfg["site"]
        full, social = self._title_pair(site, short_title, seo_title, is_home)
        override = (canonical_override or "").strip()
        canonical = override if re.match(r"^https?://", override, re.I) else abs_url(site.get("url", ""), rel)
        return {
            "full_title": full,
            "social_title": social,
            "description": (description or "").strip(),
            "canonical": canonical,
            "image": resolve_img(site, image_override),
            "og_type": og_type,
            "noindex": bool(noindex),
            "published": published or "",
            "tags": tags or [],
            "rel": rel,
        }

    def head_seo(self, cfg, seo, prefix):
        """Build the <head> SEO tags: title, description, canonical, robots, Open Graph and Twitter cards."""
        site = cfg["site"]
        h = ["<title>%s</title>" % esc(seo["full_title"])]
        if seo["description"]:
            h.append('<meta name="description" content="%s">' % attr(seo["description"]))
        if site.get("author"):
            h.append('<meta name="author" content="%s">' % attr(site["author"]))
        if seo["canonical"]:
            h.append('<link rel="canonical" href="%s">' % attr(seo["canonical"]))
        if seo["noindex"]:
            h.append('<meta name="robots" content="noindex, follow">')
        h.append('<meta property="og:type" content="%s">' % attr(seo["og_type"]))
        h.append('<meta property="og:title" content="%s">' % attr(seo["social_title"]))
        if seo["description"]:
            h.append('<meta property="og:description" content="%s">' % attr(seo["description"]))
        h.append('<meta property="og:site_name" content="%s">' % attr(site["title"]))
        if seo["canonical"]:
            h.append('<meta property="og:url" content="%s">' % attr(seo["canonical"]))
        if site.get("lang"):
            h.append('<meta property="og:locale" content="%s">' % attr(site["lang"].replace("-", "_")))
        if seo["image"]:
            h.append('<meta property="og:image" content="%s">' % attr(seo["image"]))
        if seo["og_type"] == "article":
            if seo["published"]:
                h.append('<meta property="article:published_time" content="%s">' % attr(seo["published"]))
            for t in seo["tags"]:
                if slugify(t):
                    h.append('<meta property="article:tag" content="%s">' % attr(t))
        h.append('<meta name="twitter:card" content="%s">' % ("summary_large_image" if seo["image"] else "summary"))
        h.append('<meta name="twitter:title" content="%s">' % attr(seo["social_title"]))
        if seo["description"]:
            h.append('<meta name="twitter:description" content="%s">' % attr(seo["description"]))
        if seo["image"]:
            h.append('<meta name="twitter:image" content="%s">' % attr(seo["image"]))
        tw = str(site.get("twitter") or "").strip()
        if tw:
            if not tw.startswith("@") and not _SCHEME.match(tw):
                tw = "@" + tw.lstrip("@")
            h.append('<meta name="twitter:site" content="%s">' % attr(tw))
        return h

    def doc(self, cfg, body, prefix, body_class, current, exact=True, css=None, base=None, seo=None):
        site = cfg["site"]
        st = site["title"]
        if seo is None:
            seo = self._seo_dict(
                cfg, short_title=st, description=site.get("description") or site.get("tagline") or "",
                rel="index.html", og_type="website", is_home=True,
            )
        head = ['<meta charset="utf-8">']
        if base:
            head.append('<base href="%s">' % attr(base))
        head.append('<meta name="viewport" content="width=device-width, initial-scale=1">')
        head.extend(self.head_seo(cfg, seo, prefix))
        fav = brand_favicon(site, prefix)
        if fav:
            head.append(fav)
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
        tagline = '<p class="tagline">%s</p>' % esc(site["tagline"]) if site.get("tagline") else ""
        nav = self.nav_html(cfg, prefix, current, exact)
        nav_block = '\n<nav class="site-nav" aria-label="Main"><ul>\n%s\n</ul></nav>' % nav if nav else ""
        header = (
            '<header class="site-header">%s<div class="wrap">\n'
            '<div class="brand">%s%s</div>%s\n</div></header>'
            % (brand_banner(site, prefix), brand_title(site, prefix), tagline, nav_block)
        )
        foot = site.get("footer", "").replace("{year}", str(datetime.date.today().year)).replace("{title}", st)
        footer = ""
        flogo = brand_footer(site, prefix)
        if foot.strip() or flogo:
            footer = ('<footer class="site-footer"><div class="wrap">%s%s</div></footer>'
                      % (flogo, "<p>%s</p>" % Markdown(prefix).inline(foot) if foot.strip() else ""))
        side = bool(nav_block) and (lid in SPECIAL_LAYOUTS or lid == "sidebar")
        if lid in SPECIAL_LAYOUTS:
            brand = brand_banner(site, prefix) + brand_title(site, prefix) + tagline
            main = '<main id="main" class="wrap">\n%s%s\n</main>' % (collapse_button("in-main always") + "\n" if side else "", body)
            inner = special_body(lid, site, prefix, title=st, brand=brand, nav=nav_block, main=main,
                                footer=footer)
            return ('<!DOCTYPE html>\n<html lang="%s">\n<head>\n%s\n</head>\n<body class="%s">\n'
                    '<a class="skip" href="#main">Skip to content</a>\n%s%s\n</body>\n</html>\n'
                    % (attr(site.get("lang") or "en"), "\n".join(head), attr(body_class), page_scripts(side), inner))
        button = ""
        if side:
            button = collapse_button("in-main", "Collapse sidebar", "Expand sidebar") + "\n"
        return (
            '<!DOCTYPE html>\n<html lang="%s">\n<head>\n%s\n</head>\n<body class="%s">\n'
            '<a class="skip" href="#main">Skip to content</a>\n%s%s\n<main id="main" class="wrap">\n%s%s\n</main>\n%s\n</body>\n</html>\n'
            % (attr(site.get("lang") or "en"), "\n".join(head), attr(body_class), page_scripts(side), header,
               button, body, footer)
        )

    def feed_html(self, cfg, posts=None, posts_href="posts/", tag_href="tag/", prefix="../"):
        """The blog feed, shaped by the layout: a list, a card grid or a dated archive."""
        if posts is None:
            posts = published_posts(cfg)
        if not posts:
            return '<p class="empty">No posts yet.</p>'
        lay = LAYOUTS[layout_of(cfg)]
        style = lay.get("feed", "list")
        items = []
        for n, p in enumerate(posts):
            summary = (p.get("summary") or "").strip()
            if not summary:
                summary = auto_summary(Markdown("").render(self.read_post_md(p["slug"])))
            href = "%s%s.html" % (posts_href, attr(p["slug"]))
            title = '<h2><a href="%s">%s</a></h2>\n' % (href, esc(p["title"]))
            when = nice_date(p["date"])
            if style == "archive":
                d = datetime.date.fromisoformat(clean_date(p["date"]))
                when = d.strftime("%b ") + str(d.day)
            meta = '<p class="post-meta"><time datetime="%s">%s</time></p>\n' % (attr(p["date"]), esc(when))
            tags = tags_html(p.get("tags", []), tag_href)
            summ = '<p class="post-summary">%s</p>\n' % esc(summary) if summary else ""
            if style == "cards":
                img = card_image(p.get("image"), prefix)
                cls = ["post-item"]
                if img:
                    cls.append("has-thumb")
                if lay.get("feature") and n == 0:
                    cls.append("post-feature")
                thumb = ('<a class="post-thumb" href="%s" tabindex="-1" aria-hidden="true"><img src="%s" alt="" loading="lazy"></a>\n'
                         % (href, attr(img)) if img else "")
                items.append('<li class="%s">\n%s<div class="post-body">\n%s%s%s%s</div>\n</li>'
                             % (" ".join(cls), thumb, title, meta, tags, summ))
            else:
                items.append('<li class="post-item">\n%s%s%s%s</li>' % (title, meta, tags, summ))
        if style == "archive":
            years, out = [], []
            for p, item in zip(posts, items):
                y = clean_date(p["date"])[:4]
                if not years or years[-1][0] != y:
                    years.append((y, []))
                years[-1][1].append(item)
            for y, rows in years:
                out.append('<section class="post-year">\n<h2>%s</h2>\n<ul class="post-list archive">\n%s\n</ul>\n</section>'
                           % (y, "\n".join(rows)))
            return "\n".join(out)
        return '<ul class="post-list%s">\n%s\n</ul>' % (" cards" if style == "cards" else "", "\n".join(items))

    def render_page(self, cfg, page, markdown, css=None, base=None):
        site = cfg["site"]
        prefix = page_prefix(page)
        parts = []
        if page.get("show_title", True):
            parts.append('<h1 class="page-title">%s</h1>' % esc(page["title"]))
        body = Markdown(prefix).render(markdown)
        if body:
            parts.append(body)
        if page["kind"] == "blog":
            if site.get("rss") and site.get("url"):
                parts.append('<p class="feed-links"><a href="../rss">RSS feed</a></p>')
            parts.append(self.feed_html(cfg))
        inner = '<article class="content">\n%s\n</article>' % "\n".join(parts)
        desc = (page.get("description") or "").strip() or site.get("description") or site.get("tagline") or ""
        seo = self._seo_dict(
            cfg, short_title=page["title"], seo_title=page.get("seo_title"), description=desc,
            rel=page_file(page), canonical_override=page.get("canonical"),
            image_override=page.get("image") or site.get("image"),
            noindex=bool(site.get("noindex") or page.get("noindex")), og_type="website",
            is_home=page["kind"] == "home",
        )
        html_ = self.doc(cfg, inner, prefix, "page-" + page["slug"], page["slug"], True, css=css, base=base, seo=seo)
        return html_, seo

    def page_html(self, cfg, page, markdown, css=None, base=None):
        return self.render_page(cfg, page, markdown, css, base)[0]

    def render_post(self, cfg, post, markdown, css=None, base=None):
        site = cfg["site"]
        prefix = "../../"
        body = Markdown(prefix).render(markdown)
        hero = ""
        img = card_image(post.get("image"), prefix) if LAYOUTS[layout_of(cfg)].get("hero") else ""
        if img:
            hero = '<figure class="post-hero"><img src="%s" alt=""></figure>\n' % attr(img)
        back = ""
        if find_page(cfg, "blog"):
            back = '\n<p class="post-back"><a href="../index.html">Back to all posts</a></p>'
        inner = (
            '<article class="content post">\n%s<h1 class="page-title">%s</h1>\n'
            '<p class="post-meta"><time datetime="%s">%s</time></p>\n%s%s%s\n</article>'
            % (
                hero, esc(post["title"]), attr(post["date"]), esc(nice_date(post["date"])),
                tags_html(post.get("tags", []), "../tag/"), body, back,
            )
        )
        desc = (post.get("description") or "").strip() or (post.get("summary") or "").strip() or auto_summary(body)
        seo = self._seo_dict(
            cfg, short_title=post["title"], seo_title=post.get("seo_title"), description=desc,
            rel=post_file(post["slug"]), canonical_override=post.get("canonical"),
            image_override=post.get("image") or site.get("image"),
            noindex=bool(site.get("noindex") or post.get("noindex")), og_type="article",
            published=clean_date(post.get("date")), tags=post.get("tags", []),
        )
        html_ = self.doc(cfg, inner, prefix, "page-post post-" + post["slug"], "blog", False, css=css, base=base, seo=seo)
        return html_, seo

    def post_html(self, cfg, post, markdown, css=None, base=None):
        return self.render_post(cfg, post, markdown, css, base)[0]

    def tag_html(self, cfg, name, posts, css=None, base=None):
        site = cfg["site"]
        prefix = "../../"
        inner = (
            '<article class="content">\n<h1 class="page-title">Posts tagged &ldquo;%s&rdquo;</h1>\n'
            '<p class="tag-back"><a href="../index.html">All posts</a></p>\n%s\n</article>'
            % (esc(name), self.feed_html(cfg, posts, "../posts/", "", "../../"))
        )
        seo = self._seo_dict(
            cfg, short_title="Tagged: " + name,
            description="Posts tagged \u201c%s\u201d on %s." % (name, site["title"]),
            rel="blog/tag/%s.html" % slugify(name), image_override=site.get("image"),
            noindex=bool(site.get("noindex")), og_type="website",
        )
        return self.doc(cfg, inner, prefix, "page-tag tag-" + slugify(name), "blog", False, css=css, base=base, seo=seo)

    def rss_xml(self, cfg):
        site = cfg["site"]
        base = site["url"].rstrip("/")

        def x(v):
            return _escape(str(v), quote=False)

        items, newest = [], ""
        for p in published_posts(cfg)[:50]:
            link = "%s/blog/posts/%s.html" % (base, p["slug"])
            body = Markdown(base + "/").render(self.read_post_md(p["slug"]))
            summary = (p.get("summary") or "").strip() or auto_summary(body)
            d = datetime.date.fromisoformat(clean_date(p["date"]))
            when = email.utils.format_datetime(datetime.datetime(d.year, d.month, d.day, 12, 0, tzinfo=datetime.timezone.utc))
            newest = newest or when
            cats = "".join("<category>%s</category>\n" % x(t) for t in p.get("tags", []) if slugify(t))
            items.append(
                "<item>\n<title>%s</title>\n<link>%s</link>\n<guid isPermaLink=\"true\">%s</guid>\n"
                "<pubDate>%s</pubDate>\n%s<description>%s</description>\n"
                "<content:encoded><![CDATA[%s]]></content:encoded>\n</item>"
                % (x(p["title"]), x(link), x(link), when, cats, x(summary), body.replace("]]>", "]]]]><![CDATA[>"))
            )
        # The newest post's date and not the clock: with the clock, every build made a new feed, and
        # every publish sent it again.
        built = "<lastBuildDate>%s</lastBuildDate>\n" % newest if newest else ""
        return xml_ok(
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom" xmlns:content="http://purl.org/rss/1.0/modules/content/">\n'
            "<channel>\n<title>%s</title>\n<link>%s/</link>\n<description>%s</description>\n<language>%s</language>\n"
            "%s<generator>SiteGen</generator>\n"
            '<atom:link href="%s/rss" rel="self" type="application/rss+xml"/>\n%s\n</channel>\n</rss>\n'
            % (x(site["title"]), x(base), x(site.get("tagline") or site["title"]), x(site.get("lang") or "en"),
               built, x(base), "\n".join(items))
        )

    def write_rss(self):
        site = self.cfg["site"]
        paths = [self.root / "rss", self.root / "rss.xml"]
        if site.get("rss") and site.get("url"):
            xml = self.rss_xml(self.cfg)
            for f in paths:
                if not f.is_dir():
                    write_if_changed(f, xml)
        else:
            for f in paths:
                if f.is_file() and "<generator>SiteGen</generator>" in read_text(f)[:2000]:
                    f.unlink()

    def sitemap_xml(self):
        c = self.cfg
        site = c["site"]
        url = site["url"].rstrip("/")
        rows = []

        def add(rel, lastmod=""):
            loc = _escape(url + "/" + rel.lstrip("/"), quote=False)
            lm = "<lastmod>%s</lastmod>" % lastmod if lastmod else ""
            rows.append("<url><loc>%s</loc>%s</url>" % (loc, lm))

        for p in c["pages"]:
            if not p.get("noindex"):
                add(page_file(p))
        for post in published_posts(c):
            if not post.get("noindex"):
                add(post_file(post["slug"]), clean_date(post.get("date")))
        for slug in tag_map(c):
            add("blog/tag/%s.html" % slug)
        return (
            '<?xml version="1.0" encoding="UTF-8"?>\n<!-- generated by SiteGen -->\n'
            '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n%s\n</urlset>\n' % "\n".join(rows)
        )

    def write_seo_files(self):
        """Generate sitemap.xml and robots.txt when the site URL and the relevant toggles are set.
        Files SiteGen did not create are left untouched, so a hand-written robots.txt is never overwritten."""
        site = self.cfg["site"]
        url = (site.get("url") or "").strip().rstrip("/")
        noindex = bool(site.get("noindex"))
        sm, rb = self.root / "sitemap.xml", self.root / "robots.txt"

        def is_ours(path, marker):
            return path.is_file() and marker in read_text(path)[:300]

        want_sitemap = bool(site.get("sitemap")) and bool(url) and not noindex
        if want_sitemap and not sm.is_dir() and (not sm.exists() or is_ours(sm, "generated by SiteGen")):
            write_if_changed(sm, self.sitemap_xml())
        elif not want_sitemap and is_ours(sm, "generated by SiteGen"):
            sm.unlink()

        if url and noindex:
            robots = "# generated by SiteGen\nUser-agent: *\nDisallow: /\n"
        elif want_sitemap:
            robots = "# generated by SiteGen\nUser-agent: *\nAllow: /\nSitemap: %s/sitemap.xml\n" % url
        else:
            robots = None
        if robots is not None:
            if not rb.is_dir() and (not rb.exists() or is_ours(rb, "generated by SiteGen")):
                write_if_changed(rb, robots)
        elif is_ours(rb, "generated by SiteGen"):
            rb.unlink()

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
        self.write_layout_css()
        for p in c["pages"]:
            write_if_changed(self.root / page_file(p), self.page_html(c, p, read_text(self.page_md(p["slug"]))))
        for post in c["posts"]:
            if post.get("status") == "published":
                write_if_changed(self.root / post_file(post["slug"]),
                                 self.post_html(c, post, read_text(self.p_post(post["slug"]))))
        tags = tag_map(c)
        tag_dir = self.root / "blog" / "tag"
        for slug, info in tags.items():
            write_if_changed(tag_dir / (slug + ".html"), self.tag_html(c, info["name"], info["posts"]))
        if tag_dir.is_dir():
            for f in tag_dir.glob("*.html"):
                if f.stem not in tags:
                    f.unlink()
            try:
                tag_dir.rmdir()
            except OSError:
                pass
        self.write_rss()
        self.write_seo_files()

    # ---- pages
    def unique_page_slug(self, base):
        base = slugify(base) or "page"
        taken = {p["slug"] for p in self.cfg["pages"]} | RESERVED_SLUGS
        slug, n = base, 2
        while slug in taken:
            slug = "%s-%d" % (base, n)
            n += 1
        return slug

    def add_css_stub(self, slug, title):
        css = read_text(self.css_path())
        if ("body.page-%s" % slug) not in css:
            write_text(self.css_path(), css.rstrip("\n") + "\n" + css_stub(slug, title))

    def add_page(self, title, kind):
        c = self.cfg
        if kind in ("about", "privacy", "blog"):
            existing = next((p for p in c["pages"] if p["kind"] == kind), None)
            if existing:
                return existing
        title = (title or "").strip()[:120]
        site = c["site"]
        if kind == "about":
            title, slug = title or "About", self.unique_page_slug("about")
            md = ABOUT_MD.replace("[your name]", site.get("author") or "[your name]")
        elif kind == "privacy":
            title, slug = title or "Privacy policy", self.unique_page_slug("privacy")
            md = PRIVACY_MD.replace("[DATE]", nice_date(datetime.date.today().isoformat())).replace("[SITE]", site["title"])
        elif kind == "blog":
            title, slug, md = title or "Blog", "blog", ""
        else:
            kind = "page"
            title = title or "Untitled page"
            slug, md = self.unique_page_slug(title), ""
        page = {"slug": slug, "title": title, "kind": kind, "show_title": True}
        c["pages"].append(page)
        c["nav"].append({"type": "page", "slug": slug, "label": title, "visible": True})
        write_text(self.page_md(slug), md)
        self.add_css_stub(slug, title)
        self.save_cfg()
        self.build()
        return page

    def get_page(self, slug):
        p = find_page(self.cfg, slug)
        if not p:
            raise ApiError("That page does not exist.", 404)
        return {"page": p, "markdown": read_text(self.page_md(slug)), "file": page_file(p)}

    def save_page(self, slug, d):
        p = find_page(self.cfg, slug)
        if not p:
            raise ApiError("That page does not exist.", 404)
        old = p["title"]
        title = str(d.get("title") or "").strip()[:120] or old
        p["title"] = title
        p["show_title"] = bool(d.get("show_title", True))
        apply_seo(p, d)
        for n in self.cfg["nav"]:
            if n.get("type") == "page" and n.get("slug") == slug and n.get("label") == old:
                n["label"] = title
        write_text(self.page_md(slug), str(d.get("markdown") or ""))
        self.save_cfg()
        self.build()
        return {"ok": True}

    def delete_page(self, slug):
        p = find_page(self.cfg, slug)
        if not p:
            raise ApiError("That page does not exist.", 404)
        if p["kind"] == "home":
            raise ApiError("The home page cannot be deleted.")
        self.cfg["pages"].remove(p)
        self.cfg["nav"] = [n for n in self.cfg["nav"] if not (n.get("type") == "page" and n.get("slug") == slug)]
        (self.root / page_file(p)).unlink(missing_ok=True)
        self.page_md(slug).unlink(missing_ok=True)
        self.save_cfg()
        self.build()
        return {"ok": True}

    def ensure_feed(self):
        if any(p["kind"] == "blog" for p in self.cfg["pages"]):
            return False
        self.add_page("Blog", "blog")
        return True

    # ---- posts
    def find_post(self, slug):
        return next((p for p in self.cfg["posts"] if p["slug"] == slug), None)

    def unique_post_slug(self, base, exclude=None):
        base = slugify(str(base)) or "post"
        taken = {p["slug"] for p in self.cfg["posts"] if p["slug"] != exclude}
        slug, n = base, 2
        while slug in taken:
            slug = "%s-%d" % (base, n)
            n += 1
        return slug

    def get_post(self, slug):
        p = self.find_post(slug)
        if not p:
            raise ApiError("That post does not exist.", 404)
        path = self.p_post(slug) if p["status"] == "published" else self.p_draft(slug)
        return {"post": p, "markdown": read_text(path)}

    def save_post(self, d):
        c = self.cfg
        title = str(d.get("title") or "").strip()[:200]
        publish = bool(d.get("publish"))
        if publish and not title:
            raise ApiError("Add a title before publishing.")
        title = title or "Untitled post"
        md = str(d.get("markdown") or "")
        date = clean_date(d.get("date"))
        summary = str(d.get("summary") or "").strip()[:400]
        old = str(d.get("slug") or "")
        post = self.find_post(old) if old else None
        if old and post is None:
            raise ApiError("That post no longer exists.", 404)
        # Both of these can refuse the save, so they come before anything changes.
        known = {slugify(t): t for q in c["posts"] if q is not post for t in q.get("tags", []) if slugify(t)}
        tags = clean_tags(d.get("tags"), strict=True, known=known)
        seo = apply_seo({}, d)
        was_published = bool(post and post["status"] == "published")
        now = datetime.datetime.now().isoformat(timespec="seconds")
        feed_created = False
        stale = []  # files this save replaces, removed once the text is safely in its new place

        if post is None:
            slug = self.unique_post_slug(d.get("new_slug") or title)
            post = {"slug": slug, "status": "draft", "created_at": now, "published_at": ""}
            c["posts"].append(post)
        elif post["status"] == "draft":
            wanted = slugify(str(d.get("new_slug") or "")) or slugify(title) or "post"
            if wanted != post["slug"]:
                new_slug = self.unique_post_slug(wanted, exclude=post["slug"])
                stale.append(self.p_draft(post["slug"]))
                post["slug"] = new_slug
        post.update(title=title, date=date, summary=summary, tags=tags, **seo)
        slug = post["slug"]

        if publish and not was_published:
            post["status"] = "published"
            post["published_at"] = now
            stale.append(self.p_draft(slug))
        write_text(self.p_post(slug) if post["status"] == "published" else self.p_draft(slug), md)
        for f in stale:
            f.unlink(missing_ok=True)
        if publish and not was_published:
            feed_created = self.ensure_feed()
        self.save_cfg()
        self.build()
        return {"slug": slug, "post": post, "feed_created": feed_created, "was_published": was_published}

    def unpublish_post(self, slug):
        p = self.find_post(slug)
        if not p:
            raise ApiError("That post does not exist.", 404)
        if p["status"] == "published":
            write_text(self.p_draft(slug), read_text(self.p_post(slug)))
            self.p_post(slug).unlink(missing_ok=True)
            (self.root / post_file(slug)).unlink(missing_ok=True)
            p["status"] = "draft"
            self.save_cfg()
            self.build()
        return {"ok": True}

    def delete_post(self, slug):
        p = self.find_post(slug)
        if not p:
            raise ApiError("That post does not exist.", 404)
        self.cfg["posts"].remove(p)
        self.p_post(slug).unlink(missing_ok=True)
        self.p_draft(slug).unlink(missing_ok=True)
        (self.root / post_file(slug)).unlink(missing_ok=True)
        self.save_cfg()
        self.build()
        return {"ok": True}

    # ---- css, menu, settings, uploads
    def get_css(self):
        if not self.css_path().exists():
            write_text(self.css_path(), default_css("clean"))
        return {"css": read_text(self.css_path())}

    def save_css(self, text):
        write_text(self.css_path(), str(text))
        self.write_layout_css()  # text.css follows the font sizes in style.css
        return {"ok": True}

    def clean_nav(self, nav, cfg):
        slugs = {p["slug"] for p in cfg["pages"]}
        out = []
        for n in nav if isinstance(nav, list) else []:
            if not isinstance(n, dict):
                continue
            vis = bool(n.get("visible", True))
            label = str(n.get("label", ""))[:80]
            if n.get("type") == "page" and n.get("slug") in slugs:
                out.append({"type": "page", "slug": n["slug"], "label": label, "visible": vis})
            elif n.get("type") == "link":
                out.append({"type": "link", "label": label, "url": str(n.get("url", ""))[:500], "visible": vis})
        return out

    def save_nav(self, nav):
        self.cfg["nav"] = self.clean_nav(nav, self.cfg)
        self.normalize()
        self.save_cfg()
        self.build()
        return {"ok": True}

    @staticmethod
    def clean_site(d, current):
        out = dict(current)
        for k, limit in (("title", 120), ("tagline", 200), ("footer", 400), ("author", 120), ("lang", 12)):
            if k in d:
                out[k] = str(d[k]).strip()[:limit]
        if "url" in d:
            out["url"] = str(d["url"]).strip().rstrip("/")[:300]
        if "rss" in d:
            out["rss"] = bool(d["rss"])
        if "description" in d:
            out["description"] = str(d["description"]).strip()[:320]
        if "image" in d:
            out["image"] = str(d["image"]).strip()[:400]
        if "twitter" in d:
            out["twitter"] = str(d["twitter"]).strip()[:60]
        if "noindex" in d:
            out["noindex"] = bool(d["noindex"])
        if "sitemap" in d:
            out["sitemap"] = bool(d["sitemap"])
        if d.get("layout") in LAYOUTS:
            out["layout"] = d["layout"]
        if isinstance(d.get("secure"), dict):
            out["secure"] = clean_portal(d["secure"], current.get("secure"))
        if isinstance(d.get("frame"), dict):
            out["frame"] = clean_frame(d["frame"], current.get("frame"))
        if isinstance(d.get("text"), dict):
            out["text"] = clean_text(d["text"], current.get("text"))
        if isinstance(d.get("brand"), dict):
            out["brand"] = clean_brand(d["brand"], current.get("brand"))
        out["title"] = out.get("title") or current.get("title") or "My site"
        out["lang"] = out.get("lang") or "en"
        return out

    def save_settings(self, d):
        site = self.clean_site(d, self.cfg["site"])
        url = site.get("url", "")
        if url and not re.match(r"^https?://[^\s/]+", url):
            raise ApiError("The site URL must start with http:// or https://, for example https://example.com")
        if site.get("rss"):
            if not url:
                raise ApiError("Enter your site URL to turn on the RSS feed. Feed readers need full web addresses.")
            if (self.root / "rss").is_dir():
                raise ApiError("A folder named rss already exists in the site folder. Rename or remove it to publish the feed.")
        if site.get("sitemap"):
            if not url:
                raise ApiError("Enter your site URL to generate a sitemap. It needs full web addresses.")
            if (self.root / "sitemap.xml").is_dir():
                raise ApiError("A folder named sitemap.xml already exists in the site folder. Rename or remove it to generate the sitemap.")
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
        if p.get("nav") is not None:
            cfg["nav"] = self.clean_nav(p["nav"], cfg)
        if p.get("layout") in LAYOUTS:
            cfg["site"]["layout"] = p["layout"]
        css = p.get("css") if isinstance(p.get("css"), str) else None
        if css is None:
            css = read_text(self.css_path())  # inlined so the preview never needs a stylesheet request
        view = p.get("view")

        seo_fields = {
            "seo_title": str(p.get("seo_title") or ""),
            "description": str(p.get("description") or ""),
            "image": str(p.get("image") or ""),
            "canonical": str(p.get("canonical") or ""),
            "noindex": bool(p.get("noindex")),
        }
        if view == "post":
            post = dict(
                slug=slugify(str(p.get("slug") or "")) or "post",
                title=str(p.get("title") or "").strip() or "Untitled post",
                date=clean_date(p.get("date")),
                summary=str(p.get("summary") or ""),
                tags=clean_tags(p.get("tags")),
                **seo_fields,
            )
            html_, seo = self.render_post(cfg, post, str(p.get("markdown") or ""), css=css, base="/site/blog/posts/")
            return {"html": html_, "seo": seo}

        if view == "page":
            page = find_page(cfg, str(p.get("slug") or ""))
            if not page:
                raise ApiError("That page does not exist.", 404)
            page["title"] = str(p.get("title") or "").strip() or page["title"]
            page["show_title"] = bool(p.get("show_title", True))
            page.update(seo_fields)
            md = str(p.get("markdown") or "")
            base = "/site/blog/" if page["kind"] == "blog" else "/site/"
            html_, seo = self.render_page(cfg, page, md, css=css, base=base)
            return {"html": html_, "seo": seo}
        else:
            target = str(p.get("target") or "page:index")
            kind, _, slug = target.partition(":")
            if kind == "post":
                post = next((x for x in cfg["posts"] if x["slug"] == slug), None)
                if post:
                    html_ = self.post_html(cfg, post, self.read_post_md(slug), css=css, base="/site/blog/posts/")
                    return {"html": html_}
            page = find_page(cfg, slug) or find_page(cfg, "index")
            md = read_text(self.page_md(page["slug"]))
            base = "/site/" + ("blog/" if page["kind"] == "blog" else "")
            html_, seo = self.render_page(cfg, page, md, css=css, base=base)
            return {"html": html_, "seo": seo}


# ----------------------------------------------------------------------------
# Opening sites, remembering the last one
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
    is_site = (root / META_DIR / "config.json").exists()
    if not is_site and root.exists() and not confirm:
        if any(not n.name.startswith(".") for n in root.iterdir()):
            return {
                "needs_confirm": True,
                "message": (
                    "This folder already has files that SiteGen did not create.\n\n"
                    "SiteGen will add its own files here and will overwrite index.html and any page "
                    "it generates with the same name. Existing style.css and images are kept.\n\n"
                    "Use this folder anyway?"
                ),
            }
    try:
        root.mkdir(parents=True, exist_ok=True)
    except OSError as e:
        raise ApiError("Could not create that folder: %s" % e)
    site = Site(root)
    site.load()
    CURRENT["site"] = site
    remember_folder(root)
    return {"state": site.state()}


def app_state():
    site = CURRENT["site"]
    if site is None:
        return {"folder": None, "suggest": str(Path.home() / "my-site"), "last": last_folder()}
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

    site = CURRENT["site"]
    if site is None:
        raise ApiError("Open a site folder first.", 409)

    if parts == ["pages"] and method == "POST":
        d = h.read_json()
        return {"slug": site.add_page(d.get("title", ""), d.get("kind", "page"))["slug"]}
    if len(parts) == 2 and parts[0] == "pages":
        if method == "GET":
            return site.get_page(parts[1])
        if method == "PUT":
            return site.save_page(parts[1], h.read_json())
        if method == "DELETE":
            return site.delete_page(parts[1])
    if parts == ["posts"] and method == "POST":
        return site.save_post(h.read_json())
    if len(parts) == 2 and parts[0] == "posts":
        if method == "GET":
            return site.get_post(parts[1])
        if method == "DELETE":
            return site.delete_post(parts[1])
    if len(parts) == 3 and parts[0] == "posts" and parts[2] == "unpublish" and method == "POST":
        return site.unpublish_post(parts[1])
    if parts == ["css"]:
        if method == "GET":
            return site.get_css()
        if method == "PUT":
            return site.save_css(h.read_json().get("css", ""))
    if parts == ["nav"] and method == "PUT":
        return site.save_nav(h.read_json().get("nav", []))
    if parts == ["settings"] and method == "PUT":
        return site.save_settings(h.read_json())
    if parts == ["preview"] and method == "POST":
        return site.preview(h.read_json())
    if parts == ["upload"] and method == "POST":
        return site.upload(q.get("name", ["image"])[0], h.read_body(MAX_UPLOAD))
    if parts == ["upload-font"] and method == "POST":
        return save_font_file(site.root, q.get("name", ["font"])[0], h.read_body(MAX_FONT + 1))
    if parts == ["build"] and method == "POST":
        site.build()
        return {"ok": True}
    if parts == ["deploy"]:
        if method == "GET":
            return deploy_info(site)
        if method == "PUT":
            return save_deploy(site, h.read_json())
    if parts == ["publish"] and method == "POST":
        d = h.read_json()
        return start_publish(site, d, dry=bool(d.get("dry")), test=bool(d.get("test")))
    if parts == ["publish", "status"] and method == "GET":
        return job_status(q.get("since", ["0"])[0])
    if parts == ["publish", "cancel"] and method == "POST":
        return cancel_publish()
    raise ApiError("Unknown request.", 404)


class Handler(BaseHTTPRequestHandler):
    head_only = False
    server_version = "SiteGen"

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
        site = CURRENT["site"]
        if site is None:
            return self.send_text(404, "No site is open.")
        rel = unquote(rel)
        if "\x00" in rel:
            return self.send_text(404, "Not found")
        target = (site.root / rel).resolve()
        try:
            parts = target.relative_to(site.root).parts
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
        if ctype.startswith("text/") or ctype.endswith("xml") or ctype == "application/javascript":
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
# Editor UI (served to your browser; this part uses JavaScript, generated sites do not)
# ----------------------------------------------------------------------------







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


UI_HTML = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>SiteGen</title>
<style>
:root {
  color-scheme: light;
  --ink: #1a2130; --ink2: #252e42; --paper: #eef1f6; --panel: #ffffff; --panel2: #f7f9fc; --field: #ffffff;
  --line: #d3d9e3; --text: #1c2432; --muted: #5b6678; --accent: #2c5fe6;
  --primary: #2c5fe6; --primary-d: #2249b8;
  --btn-bg: #ffffff; --btn-hover: #f7f9fc; --btn-line-hover: #aab3c2;
  --side: #e5e9f0; --side-hover: #d9dfe9; --side-active: #ffffff;
  --right: #dde2ea; --right-bar: #eef1f6;
  --danger: #b3261e; --amber: #8a5a00; --amber-bg: #fff8e6; --amber-line: #e2c98f;
  --ok: #1c7a45; --ok-bg: #eefaf3; --ok-line: #a9d9bd;
}
:root[data-theme="dark"] {
  color-scheme: dark;
  --ink: #0b0f19; --ink2: #1a2233; --paper: #0f1420; --panel: #161c2a; --panel2: #1b2233; --field: #0f1522;
  --line: #2c3548; --text: #e2e8f4; --muted: #98a3b8; --accent: #7ea2ff;
  --primary: #3d68e6; --primary-d: #5079ee;
  --btn-bg: #1f2740; --btn-hover: #263050; --btn-line-hover: #4a5878;
  --side: #121826; --side-hover: #1d2536; --side-active: #1f2940;
  --right: #0c111b; --right-bar: #131a28;
  --danger: #ff8a80; --amber: #f0c060; --amber-bg: #2b2412; --amber-line: #5a4a1e;
  --ok: #5fd69a; --ok-bg: #12281c; --ok-line: #24593a;
}
* { box-sizing: border-box; }
[hidden] { display: none !important; }
html, body { height: 100%; margin: 0; }
body { font: 14px/1.45 system-ui, -apple-system, "Segoe UI", Roboto, sans-serif; color: var(--text); background: var(--paper); }
button, input, select, textarea { font: inherit; color: inherit; }
button { border: 1px solid var(--line); background: var(--btn-bg); padding: 5px 11px; border-radius: 6px; cursor: pointer; }
button:hover { border-color: var(--btn-line-hover); background: var(--btn-hover); }
button.primary { background: var(--primary); border-color: var(--primary); color: #fff; }
button.primary:hover { background: var(--primary-d); border-color: var(--primary-d); }
button.danger { color: var(--danger); }
input[type=text], input[type=date], input:not([type]), input[type=url], select {
  border: 1px solid var(--line); border-radius: 6px; padding: 5px 8px; background: var(--field); min-width: 0;
}
:focus-visible { outline: 2px solid var(--accent); outline-offset: 1px; }
.grow { flex: 1; }
.hint { color: var(--muted); font-size: 12px; }

#workspace { display: flex; flex-direction: column; height: 100vh; }
#top { background: var(--ink); border-bottom: 1px solid var(--ink2); color: #fff; display: flex; flex-wrap: wrap; align-items: center; gap: 6px; padding: 8px 12px; }
#top button { padding: 4px 9px; background: transparent; border-color: #3b465e; color: #e8ecf5; }
#top button:hover { background: var(--ink2); border-color: #5a6785; }
#top .brand { font-weight: 700; margin-right: 6px; letter-spacing: 0.01em; }
#top .sep { width: 1px; height: 22px; background: #3b465e; margin: 0 6px; }
#folder { color: #9aa6bf; font: 12px ui-monospace, Consolas, monospace; max-width: 150px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
#dirty { color: #ffd479; font-size: 12px; }

#main { flex: 1; min-height: 0; display: grid; grid-template-columns: 220px minmax(0, 1fr) minmax(0, 1fr); }
#side { background: var(--side); border-right: 1px solid var(--line); overflow: auto; padding: 8px; }
#side h3 { font-size: 12px; font-weight: 600; color: var(--muted); margin: 14px 6px 4px; }
#side h3:first-child { margin-top: 4px; }
.item { display: flex; justify-content: space-between; align-items: center; gap: 6px; width: 100%; text-align: left; border: 0; background: transparent; padding: 6px 8px; border-radius: 6px; }
.item:hover { background: var(--side-hover); }
.item.active { background: var(--side-active); box-shadow: inset 3px 0 0 var(--accent); }
.item .t { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
.chip { font-size: 11px; padding: 1px 7px; border-radius: 99px; border: 1px solid var(--line); white-space: nowrap; }
.chip.draft { color: var(--amber); border-color: var(--amber-line); background: var(--amber-bg); }
.chip.pub { color: var(--ok); border-color: var(--ok-line); background: var(--ok-bg); }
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
.md-tools button { padding: 2px 9px; font-size: 13px; }
.code { flex: 1; width: 100%; min-height: 240px; border: 0; resize: none; padding: 14px; background: var(--panel); color: var(--text);
  font: 14px/20px ui-monospace, "SF Mono", Consolas, "DejaVu Sans Mono", monospace; tab-size: 2; }
.slug-wrap { display: inline-flex; align-items: center; gap: 2px; color: var(--muted); }
.slug-wrap input { width: 150px; }
.pad { padding: 14px; display: flex; flex-direction: column; gap: 12px; max-width: 560px; }
.field { display: flex; flex-direction: column; gap: 4px; }
.field input { width: 100%; }
.nav-row { display: flex; flex-wrap: wrap; align-items: center; gap: 8px; padding: 8px 10px; border-bottom: 1px solid var(--line); }
.nav-row.off .n-label { opacity: 0.55; }
.nav-row .n-label { width: 150px; }
.nav-row .n-url { flex: 1; min-width: 160px; }
.nav-row .n-target { color: var(--muted); font: 12px ui-monospace, Consolas, monospace; }

#right { display: flex; flex-direction: column; min-width: 0; min-height: 0; background: var(--right); }
#right .bar { background: var(--right-bar); }
#right a { color: var(--accent); }
#preview { flex: 1; width: 100%; border: 0; background: #fff; }
#toast { position: fixed; bottom: 18px; left: 50%; transform: translateX(-50%); background: var(--ink); color: #fff; padding: 8px 16px; border-radius: 8px; opacity: 0; pointer-events: none; transition: opacity 0.15s; }
#toast.show { opacity: 1; }
#toast.bad { background: #b3261e; }
.tagpick { display: inline-flex; flex-wrap: wrap; gap: 4px; align-items: center; }
.tagpick button { padding: 1px 9px; font-size: 12px; border-radius: 99px; }
.tagpick button.on { background: var(--primary); border-color: var(--primary); color: #fff; }
details.seo { border-top: 1px solid var(--line); background: var(--panel2); }
details.seo > summary { cursor: pointer; padding: 8px 10px; font-weight: 600; list-style: none; display: flex; align-items: center; gap: 8px; }
details.seo > summary::-webkit-details-marker { display: none; }
details.seo > summary::before { content: "\25B8"; color: var(--muted); font-size: 12px; }
details.seo[open] > summary::before { content: "\25BE"; }
details.seo .seo-note { font-weight: 400; color: var(--muted); font-size: 12px; }
.seo-grid { padding: 4px 10px 12px; display: flex; flex-direction: column; gap: 10px; max-width: 620px; }
.seo-grid .field textarea { border: 1px solid var(--line); border-radius: 6px; padding: 5px 8px; background: var(--field); color: var(--text); resize: vertical; font: inherit; }
.hint.warn { color: var(--amber); }
.snippet { border: 1px solid var(--line); border-radius: 8px; padding: 10px 12px; background: var(--panel); }
.snip-url { color: var(--ok); font-size: 12px; word-break: break-all; }
.snip-title { color: #1a4fd0; font-size: 17px; line-height: 1.3; margin: 2px 0; }
:root[data-theme="dark"] .snip-title { color: #9bb8ff; }
.snip-desc { color: var(--muted); font-size: 13px; }
.snip-flag { margin-top: 6px; color: var(--amber); font-size: 12px; }

.log { flex: 1; min-height: 160px; margin: 0; padding: 10px 12px; overflow: auto; white-space: pre-wrap;
  background: var(--field); border-top: 1px solid var(--line); font: 12px/1.5 ui-monospace, Consolas, monospace; }
.log .bad { color: var(--danger); }
.dot { display: inline-block; width: 8px; height: 8px; border-radius: 50%; background: var(--muted); margin-right: 5px; }
.dot.on { background: var(--ok, #1c7a45); }
.tools { display: flex; flex-wrap: wrap; gap: 4px 14px; }
#welcome { max-width: 520px; margin: 12vh auto; background: var(--panel); border: 1px solid var(--line); border-radius: 10px; padding: 28px; }
#welcome h1 { margin: 0 0 6px; font-size: 22px; }
#welcome p { color: var(--muted); margin: 0 0 18px; }
#welcome .row { display: flex; gap: 8px; margin-bottom: 12px; }
#welcome .row input { flex: 1; }
</style>
<script>
(function () {
  var t = null;
  try { t = localStorage.getItem("sitegen-theme"); } catch (e) { t = null; }
  if (t !== "dark" && t !== "light") t = (window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches) ? "dark" : "light";
  document.documentElement.setAttribute("data-theme", t);
})();
</script>
</head>
<body>

<div id="welcome" hidden>
  <h1>SiteGen</h1>
  <p>Choose the folder where your site lives. If the folder is new or empty, a fresh site is created there. If it holds a SiteGen site, it opens as you left it.</p>
  <div class="row">
    <input id="w-path" aria-label="Site folder path" placeholder="/home/you/my-site">
    <button id="w-browse">Browse</button>
  </div>
  <button id="w-open" class="primary">Open site</button>
</div>

<div id="workspace" hidden>
  <div id="top">
    <span class="brand">SiteGen</span>
    <button data-act="add-page">Add page</button>
    <button data-act="blog" id="b-blog">Define blog feed</button>
    <button data-act="about" id="b-about">Define about page</button>
    <button data-act="privacy" id="b-privacy">Define privacy policy</button>
    <span class="sep"></span>
    <button data-act="add-post">Add blog post</button>
    <span class="sep"></span>
    <button data-act="css">Layout and CSS</button>
    <button data-act="menu">Edit menu</button>
    <button data-act="settings">Site settings</button>
    <span class="grow"></span>
    <span id="dirty" hidden>Unsaved changes</span>
    <span id="folder" title=""></span>
    <button data-act="theme" id="b-theme">Dark mode</button>
    <button data-act="publish">Publish</button>
    <button data-act="switch">Switch folder</button>
    <button data-act="quit">Quit</button>
  </div>
  <div id="main">
    <aside id="side" aria-label="Pages and posts"></aside>
    <section id="left" aria-label="Editor"></section>
    <section id="right" aria-label="Preview">
      <div class="bar"><span class="hint">Live preview</span><span class="grow"></span><a id="open-built" href="/site/index.html" target="_blank" rel="noopener">Open built site in a tab</a></div>
      <iframe id="preview" title="Site preview" sandbox="allow-same-origin allow-popups allow-popups-to-escape-sandbox"></iframe>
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
let navDraft = [];
let timer = null;

const PAGE_TPL = `
<div class="fill">
  <div class="bar">
    <input id="p-title" class="title-input" placeholder="Page title" aria-label="Page title">
    <button id="p-save" class="primary">Save</button>
  </div>
  <div class="bar sub">
    <label><input type="checkbox" id="p-show"> Show the title at the top of the page</label>
    <span class="grow"></span>
    <span class="hint" id="p-file"></span>
    <button id="p-delete" class="danger">Delete page</button>
  </div>
  SEOBLOCK
  MDTOOLS
  <textarea id="md" class="code" spellcheck="true" placeholder="Write in Markdown"></textarea>
</div>`;

const MD_TOOLS = `
<div class="md-tools">
  <button data-md="bold"><b>Bold</b></button>
  <button data-md="italic"><i>Italic</i></button>
  <button data-md="heading">Heading</button>
  <button data-md="link">Link</button>
  <button data-md="image" title="Upload an image and insert it at the cursor. You can also paste or drag images into the text.">Upload image</button>
  <button data-md="code">Code</button>
  <button data-md="list">List</button>
  <button data-md="quote">Quote</button>
  <span class="hint">Links and images use paths from the site root, for example about.html or assets/photo.png</span>
  <input type="file" id="img-file" accept="image/*" hidden>
</div>`;

const POST_TPL = `
<div class="fill">
  <div class="bar">
    <input id="t-title" class="title-input" placeholder="Post title" aria-label="Post title">
    <span id="t-status" class="chip"></span>
    <button id="t-save">Save</button>
    <button id="t-publish" class="primary">Publish</button>
    <button id="t-unpublish">Unpublish</button>
  </div>
  <div class="bar sub">
    <label>Date <input type="date" id="t-date"></label>
    <label>Address <span class="slug-wrap">blog/posts/<input id="t-slug" aria-label="Post address"></span>.html</label>
    <label class="wide">Summary <input id="t-summary" placeholder="Optional. Defaults to the first paragraph."></label>
    <button id="t-delete" class="danger">Delete</button>
  </div>
  <div class="bar sub">
    <label class="wide">Tags <input id="t-tags" placeholder="Life, Tech (separate with commas)"></label>
    <span class="tagpick" id="t-tagpick" aria-label="Existing tags"></span>
  </div>
  SEOBLOCK
  MDTOOLS
  <textarea id="md" class="code" spellcheck="true" placeholder="Write your post in Markdown"></textarea>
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
    <button id="jump-global">Go to global</button>
    <button id="jump-pages">Go to page specific</button>
  </div>
  <textarea id="css" class="code" spellcheck="false" wrap="off"></textarea>
</div>`;

const MENU_TPL = `
<div class="fill">
  <div class="bar">
    <strong>Menu</strong>
    <span class="hint">Untick a page to hide it from the menu. The page itself stays.</span>
    <span class="grow"></span>
    <button id="nav-save" class="primary">Save menu</button>
  </div>
  <div id="nav-rows"></div>
  <div class="bar sub">
    <strong>Add a custom link</strong>
    <input id="nl-label" placeholder="Label" aria-label="Link label" style="width:130px">
    <input id="nl-url" placeholder="https://example.com" aria-label="Link address" style="flex:1;min-width:160px">
    <button id="nl-add">Add link</button>
  </div>
</div>`;

const SET_TPL = `
<div class="fill">
  <div class="bar"><strong>Site settings</strong><span class="grow"></span><button id="s-save" class="primary">Save settings</button></div>
  <div class="pad">
    <label class="field">Site title <input id="s-title"></label>
    <label class="field">Tagline <input id="s-tagline" placeholder="Shown under the site title"></label>
    <label class="field">Meta description <textarea id="s-description" rows="2" maxlength="320" placeholder="Default description for search results and social cards. Pages and posts can override it."></textarea><span class="hint" id="s-description-count"></span></label>
    <label class="field">Footer text <input id="s-footer"><span class="hint">You can use {year} and {title}. Inline markdown works.</span></label>
    <label class="field">Author name <input id="s-author"></label>
    <label class="field">Site URL <input id="s-url" placeholder="https://example.com"><span class="hint">Used for the RSS feed, canonical links, the sitemap and social tags. All of these need full web addresses. No trailing slash needed.</span></label>
    <label><input type="checkbox" id="s-rss"> Publish an RSS feed at <b id="s-rss-addr"></b></label>
    <label><input type="checkbox" id="s-sitemap"> Generate a sitemap at <b id="s-sitemap-addr"></b> and a matching robots.txt</label>
    <label class="field">Default social image <input id="s-image" placeholder="assets/cover.jpg or a full URL"><span class="hint">Shown when a page is shared and no page or post sets its own image. Relative paths need the site URL.</span></label>
    <label class="field">Twitter / X handle <input id="s-twitter" placeholder="@yourhandle" style="max-width:220px"></label>
    <label><input type="checkbox" id="s-noindex"> Ask search engines not to index this site<span class="hint" style="display:block">Adds a noindex tag to every page and makes robots.txt disallow crawling. Use for a staging site.</span></label>
    <label class="field">Language code <input id="s-lang" placeholder="en" style="max-width:100px"></label>
    PORTALBOX
  </div>
</div>`;

async function api(method, path, body) {
  const opt = { method, headers: { "X-Token": TOKEN } };
  if (body !== undefined) {
    opt.headers["Content-Type"] = "application/json";
    opt.body = JSON.stringify(body);
  }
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
  toast.t = setTimeout(() => { t.className = ""; }, 2800);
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
function markDirty() { edits += 1; setDirty(true); schedulePreview(); }
async function guard() { return !dirty || window.confirm("You have unsaved changes. Discard them?"); }
function slugify(s) {
  return s.normalize("NFKD").replace(/[\u0300-\u036f]/g, "").toLowerCase().replace(/[^a-z0-9]+/g, "-").replace(/^-+|-+$/g, "").slice(0, 80);
}
function today() { return new Date().toLocaleDateString("en-CA"); }

/* ---------- SEO block ---------- */
function seoBlock(pfx, kind) {
  return `
<details class="seo">
  <summary>SEO and social sharing <span class="seo-note">title, description, image, indexing</span></summary>
  <div class="seo-grid">
    <label class="field">Title tag override <input id="${pfx}-seotitle" maxlength="120" placeholder="Defaults to the ${kind} title, followed by the site name"></label>
    <label class="field">Meta description <textarea id="${pfx}-desc" rows="2" maxlength="320" placeholder="Shown in search results and social cards${kind === "post" ? ". Defaults to the summary, then the first paragraph." : ". Defaults to the site meta description."}"></textarea><span class="hint" id="${pfx}-desc-count"></span></label>
    <label class="field">Social image <input id="${pfx}-image" placeholder="assets/cover.jpg or a full URL. Defaults to the site image."></label>
    <label class="field">Canonical URL <input id="${pfx}-canonical" placeholder="Leave blank unless this ${kind} is also published at another URL"></label>
    <label><input type="checkbox" id="${pfx}-noindex"> Ask search engines not to index this ${kind}</label>
    <div class="field"><span class="hint">Search result preview</span><div class="snippet" id="${pfx}-snippet" hidden></div></div>
  </div>
</details>`;
}

function setSeo(pfx, rec) {
  $("#" + pfx + "-seotitle").value = rec.seo_title || "";
  $("#" + pfx + "-desc").value = rec.description || "";
  $("#" + pfx + "-image").value = rec.image || "";
  $("#" + pfx + "-canonical").value = rec.canonical || "";
  $("#" + pfx + "-noindex").checked = !!rec.noindex;
}

function seoVals(pfx) {
  return {
    seo_title: $("#" + pfx + "-seotitle").value,
    description: $("#" + pfx + "-desc").value,
    image: $("#" + pfx + "-image").value,
    canonical: $("#" + pfx + "-canonical").value,
    noindex: $("#" + pfx + "-noindex").checked,
  };
}

function descCount(id) {
  const el = $("#" + id + "-count");
  if (!el) return;
  const n = ($("#" + id).value || "").trim().length;
  el.textContent = n ? n + " characters" + (n > 160 ? ", may be shortened in search results" : "") : "";
  el.className = "hint" + (n > 160 ? " warn" : "");
}

function bindSeo(pfx) {
  ["seotitle", "desc", "image", "canonical"].forEach((k) => {
    const el = $("#" + pfx + "-" + k);
    if (el) el.addEventListener("input", markDirty);
  });
  $("#" + pfx + "-noindex").addEventListener("change", markDirty);
  $("#" + pfx + "-desc").addEventListener("input", () => descCount(pfx + "-desc"));
  descCount(pfx + "-desc");
}

function updateSeoUi(seo) {
  if (!view.pfx || !seo) return;
  const snip = $("#" + view.pfx + "-snippet");
  if (!snip) return;
  snip.hidden = false;
  snip.innerHTML = "";
  const parts = [
    ["snip-url", seo.canonical || seo.rel || ""],
    ["snip-title", seo.full_title || ""],
    ["snip-desc", seo.description || "No meta description set. Search engines will choose text from the page."],
  ];
  parts.forEach(([cls, text]) => {
    const el = document.createElement("div");
    el.className = cls;
    el.textContent = text;
    snip.appendChild(el);
  });
  if (seo.noindex) {
    const w = document.createElement("div");
    w.className = "snip-flag";
    w.textContent = "Marked noindex, so this will be kept out of search engines.";
    snip.appendChild(w);
  }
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
function schedulePreview() { clearTimeout(timer); timer = setTimeout(renderPreview, 250); }

function previewPayload() {
  switch (view.type) {
    case "page": return { view: "page", slug: view.slug, title: $("#p-title").value, show_title: $("#p-show").checked, markdown: $("#md").value, ...seoVals("p") };
    case "post": return { view: "post", slug: $("#t-slug").value || slugify($("#t-title").value), title: $("#t-title").value, date: $("#t-date").value, summary: $("#t-summary").value, tags: $("#t-tags").value, markdown: $("#md").value, ...seoVals("t") };
    case "css": return { view: "css", target: $("#css-target").value, css: themeCss($("#css").value), layout: $("#layout").value };
    case "menu": return { view: "menu", target: "page:index", nav: navDraft };
    case "settings": return { view: "settings", target: "page:index", site: readSettings() };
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
    updateSeoUi(r.seo);
  } catch (e) { toast(e.message, "bad"); }
}

/* ---------- markdown toolbar ---------- */
function insertAt(ta, text) {
  ta.setRangeText(text, ta.selectionStart, ta.selectionEnd, "end");
  ta.dispatchEvent(new Event("input"));
  ta.focus();
}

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
  else if (kind === "code") wrap("`", "`", "code");
  else if (kind === "link") wrap("[", "](https://)", "link text");
  else if (kind === "heading") prefix("## ");
  else if (kind === "list") prefix("- ");
  else if (kind === "quote") prefix("> ");
  ta.dispatchEvent(new Event("input"));
  ta.focus();
}

async function uploadImage(file, ta) {
  const r = await fetch("/api/upload?name=" + encodeURIComponent(file.name), { method: "POST", headers: { "X-Token": TOKEN }, body: file });
  const d = await r.json();
  if (!r.ok) throw new Error(d.error || "Upload failed");
  insertAt(ta, "![" + file.name.replace(/\.[^.]+$/, "") + "](" + d.path + ")");
  toast("Image added to assets");
}

function bindEditor() {
  const ta = $("#md");
  ta.addEventListener("input", markDirty);
  $$(".md-tools button").forEach((b) => b.addEventListener("click", () => {
    if (b.dataset.md === "image") pickImages(ta); else applyMd(ta, b.dataset.md);
  }));
  wireImages(ta);
}

/* ---------- sidebar and top bar ---------- */
function renderTop() {
  const has = (k) => S.pages.some((p) => p.kind === k);
  $("#b-blog").textContent = has("blog") ? "Blog feed" : "Define blog feed";
  $("#b-about").textContent = has("about") ? "About page" : "Define about page";
  $("#b-privacy").textContent = has("privacy") ? "Privacy policy" : "Define privacy policy";
  $("#folder").textContent = S.folder;
  $("#folder").title = S.folder;
}

function renderSide() {
  const side = $("#side");
  side.innerHTML = "";
  const h = (t) => { const e = document.createElement("h3"); e.textContent = t; side.appendChild(e); };
  const item = (label, chip, active, fn) => {
    const b = document.createElement("button");
    b.className = "item" + (active ? " active" : "");
    const t = document.createElement("span"); t.className = "t"; t.textContent = label; b.appendChild(t);
    if (chip) { const c = document.createElement("span"); c.className = "chip " + chip[1]; c.textContent = chip[0]; b.appendChild(c); }
    b.addEventListener("click", fn);
    side.appendChild(b);
  };
  h("Pages");
  S.pages.forEach((p) => item(p.title, null, view.type === "page" && view.slug === p.slug, () => go(() => openPage(p.slug))));
  h("Blog posts");
  const posts = S.posts.slice().sort((a, b) => (b.date + b.created_at).localeCompare(a.date + a.created_at));
  if (!posts.length) { const e = document.createElement("div"); e.className = "empty"; e.textContent = "No posts yet."; side.appendChild(e); }
  posts.forEach((p) => item(p.title, p.status === "published" ? ["Published", "pub"] : ["Draft", "draft"], view.type === "post" && view.slug === p.slug, () => go(() => openPost(p.slug))));
}

async function refresh() { S = await api("GET", "state"); renderTop(); renderSide(); }
async function go(fn) {
  if (!(await guard())) return;
  setDirty(false);
  try { await fn(); } catch (e) { toast(e.message, "bad"); }
}

/* ---------- pages ---------- */
async function openPage(slug) {
  const d = await api("GET", "pages/" + encodeURIComponent(slug));
  view = { type: "page", slug, pfx: "p" };
  $("#left").innerHTML = PAGE_TPL.replace("SEOBLOCK", seoBlock("p", "page")).replace("MDTOOLS", MD_TOOLS);
  $("#p-title").value = d.page.title;
  $("#p-show").checked = d.page.show_title;
  $("#md").value = d.markdown;
  $("#p-file").textContent = d.file;
  $("#p-delete").hidden = d.page.kind === "home";
  $("#p-title").addEventListener("input", markDirty);
  $("#p-show").addEventListener("change", markDirty);
  $("#p-save").addEventListener("click", savePage);
  $("#p-delete").addEventListener("click", deletePage);
  setSeo("p", d.page);
  bindSeo("p");
  bindEditor();
  renderSide();
  renderPreview();
}

const savePage = oneSave(async () => {
  try {
    await api("PUT", "pages/" + encodeURIComponent(view.slug), { title: $("#p-title").value, show_title: $("#p-show").checked, markdown: $("#md").value, ...seoVals("p") });
    setDirty(false);
    await refresh();
    toast("Saved");
  } catch (e) { toast(e.message, "bad"); }
});

async function deletePage() {
  if (!window.confirm("Delete this page and its generated file? This cannot be undone.")) return;
  try {
    await api("DELETE", "pages/" + encodeURIComponent(view.slug));
    setDirty(false);
    await refresh();
    toast("Deleted");
    await openPage("index");
  } catch (e) { toast(e.message, "bad"); }
}

async function ensureKind(kind, title) {
  let p = S.pages.find((x) => x.kind === kind);
  if (!p) {
    const r = await api("POST", "pages", { title, kind });
    await refresh();
    p = S.pages.find((x) => x.slug === r.slug);
  }
  return p;
}

/* ---------- posts ---------- */
let slugTouched = false;

async function openPost(slug) {
  let post, markdown;
  if (slug) {
    const d = await api("GET", "posts/" + encodeURIComponent(slug));
    post = d.post; markdown = d.markdown;
  } else {
    post = { slug: "", title: "", date: today(), summary: "", status: "new" };
    markdown = "";
  }
  view = { type: "post", slug: post.slug, status: post.status, pfx: "t" };
  $("#left").innerHTML = POST_TPL.replace("SEOBLOCK", seoBlock("t", "post")).replace("MDTOOLS", MD_TOOLS);
  $("#t-title").value = post.title;
  $("#t-date").value = post.date;
  $("#t-slug").value = post.slug;
  $("#t-summary").value = post.summary || "";
  $("#t-tags").value = (post.tags || []).join(", ");
  $("#md").value = markdown;
  slugTouched = !!slug;
  $("#t-title").addEventListener("input", () => {
    if (!slugTouched && view.status !== "published") $("#t-slug").value = slugify($("#t-title").value);
    markDirty();
  });
  $("#t-slug").addEventListener("input", () => { slugTouched = true; markDirty(); });
  $("#t-date").addEventListener("input", markDirty);
  $("#t-summary").addEventListener("input", markDirty);
  $("#t-tags").addEventListener("input", () => { renderTagPick(); markDirty(); });
  $("#t-save").addEventListener("click", () => savePost(false));
  $("#t-publish").addEventListener("click", () => savePost(true));
  $("#t-unpublish").addEventListener("click", unpublishPost);
  $("#t-delete").addEventListener("click", deletePost);
  setSeo("t", post);
  bindSeo("t");
  bindEditor();
  syncPostButtons();
  renderTagPick();
  renderSide();
  renderPreview();
  if (!slug) $("#t-title").focus();
}

function parseTags(v) { return v.split(",").map((x) => x.trim()).filter(Boolean); }

function renderTagPick() {
  const box = $("#t-tagpick");
  if (!box) return;
  box.innerHTML = "";
  const current = parseTags($("#t-tags").value).map(slugify);
  const known = new Map();
  S.posts.forEach((p) => (p.tags || []).forEach((t) => { if (slugify(t) && !known.has(slugify(t))) known.set(slugify(t), t); }));
  if (!known.size) {
    const h = document.createElement("span");
    h.className = "hint";
    h.textContent = "Tags you use will appear here for one click reuse.";
    box.appendChild(h);
    return;
  }
  known.forEach((name, key) => {
    const b = document.createElement("button");
    b.type = "button";
    b.textContent = name;
    const on = current.includes(key);
    b.className = on ? "on" : "";
    b.setAttribute("aria-pressed", on ? "true" : "false");
    b.addEventListener("click", () => {
      let list = parseTags($("#t-tags").value);
      if (list.some((x) => slugify(x) === key)) list = list.filter((x) => slugify(x) !== key); else list.push(name);
      $("#t-tags").value = list.join(", ");
      renderTagPick();
      markDirty();
    });
    box.appendChild(b);
  });
}

function syncPostButtons() {
  const pub = view.status === "published";
  const chip = $("#t-status");
  chip.textContent = pub ? "Published" : view.status === "draft" ? "Draft" : "New";
  chip.className = "chip " + (pub ? "pub" : "draft");
  $("#t-save").hidden = pub;
  $("#t-unpublish").hidden = !pub;
  $("#t-publish").textContent = pub ? "Update post" : "Publish";
  $("#t-slug").disabled = pub;
  $("#t-delete").hidden = !view.slug;
}

const savePost = oneSave(async (publish) => {
  const body = {
    slug: view.slug || "", new_slug: $("#t-slug").value, title: $("#t-title").value, date: $("#t-date").value,
    summary: $("#t-summary").value, tags: $("#t-tags").value, markdown: $("#md").value, publish, ...seoVals("t"),
  };
  try {
    const r = await api("POST", "posts", body);
    view.slug = r.slug; view.status = r.post.status;
    $("#t-slug").value = r.slug;
    setDirty(false);
    await refresh();
    syncPostButtons();
    renderTagPick();
    let msg = r.was_published ? "Updated" : publish ? "Published" : "Saved";
    if (r.feed_created) msg += ". Blog feed page created.";
    toast(msg);
  } catch (e) { toast(e.message, "bad"); }
});

async function unpublishPost() {
  if (!window.confirm("Unpublish this post? It goes back to drafts and leaves the blog feed.")) return;
  try {
    await api("POST", "posts/" + encodeURIComponent(view.slug) + "/unpublish");
    view.status = "draft";
    await refresh();
    syncPostButtons();
    toast("Unpublished");
  } catch (e) { toast(e.message, "bad"); }
}

async function deletePost() {
  if (!window.confirm("Delete this post permanently? This cannot be undone.")) return;
  try {
    await api("DELETE", "posts/" + encodeURIComponent(view.slug));
    setDirty(false);
    await refresh();
    toast("Deleted");
    await openPage("index");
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
  S.pages.forEach((p) => { const o = document.createElement("option"); o.value = "page:" + p.slug; o.textContent = "Page: " + p.title; tg.appendChild(o); });
  S.posts.forEach((p) => { const o = document.createElement("option"); o.value = "post:" + p.slug; o.textContent = "Post: " + p.title; tg.appendChild(o); });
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
  if (!window.confirm("Replace the theme variables at the top of your CSS with \"" + t.label + "\"?\n\nAny edits you made inside that top :root block are overwritten. Your base styles and page specific rules stay as they are.")) return;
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
  const line = ta.value.slice(0, i).split("\n").length - 1;
  ta.focus();
  ta.setSelectionRange(i, i);
  ta.scrollTop = Math.max(0, (line - 1) * lh);
}

const saveCss = oneSave(async () => {
  try {
    await api("PUT", "css", { css: $("#css").value });
    setDirty(false);
    toast("Saved");
  } catch (e) { toast(e.message, "bad"); }
});

/* ---------- menu ---------- */
async function openMenu() {
  navDraft = JSON.parse(JSON.stringify(S.nav));
  view = { type: "menu" };
  $("#left").innerHTML = MENU_TPL;
  $("#nav-save").addEventListener("click", saveMenu);
  $("#nl-add").addEventListener("click", () => {
    const label = $("#nl-label").value.trim(), url = $("#nl-url").value.trim();
    if (!label || !url) { toast("Enter both a label and an address.", "bad"); return; }
    navDraft.push({ type: "link", label, url, visible: true });
    $("#nl-label").value = ""; $("#nl-url").value = "";
    renderNavRows(); markDirty();
  });
  renderNavRows();
  renderSide();
  renderPreview();
}

function renderNavRows() {
  const box = $("#nav-rows");
  box.innerHTML = "";
  navDraft.forEach((n, i) => {
    const row = document.createElement("div");
    row.className = "nav-row" + (n.visible ? "" : " off");
    row.innerHTML = `<label><input type="checkbox" class="n-vis"> In menu</label><input class="n-label" aria-label="Menu label"><span class="n-target"></span><input class="n-url" aria-label="Link address" placeholder="https://example.com"><span class="grow"></span><button class="n-up">Up</button><button class="n-down">Down</button><button class="n-del danger">Remove</button>`;
    const page = n.type === "page" ? S.pages.find((p) => p.slug === n.slug) : null;
    $(".n-vis", row).checked = n.visible;
    $(".n-label", row).value = n.label;
    $(".n-target", row).textContent = page ? (page.kind === "home" ? "index.html" : page.kind === "blog" ? "blog/index.html" : page.slug + ".html") : "";
    $(".n-target", row).hidden = !page;
    $(".n-url", row).value = n.url || "";
    $(".n-url", row).hidden = !!page;
    $(".n-del", row).hidden = !!page;
    $(".n-vis", row).addEventListener("change", (ev) => { n.visible = ev.target.checked; row.classList.toggle("off", !n.visible); markDirty(); });
    $(".n-label", row).addEventListener("input", (ev) => { n.label = ev.target.value; markDirty(); });
    $(".n-url", row).addEventListener("input", (ev) => { n.url = ev.target.value; markDirty(); });
    $(".n-up", row).addEventListener("click", () => { if (i > 0) { [navDraft[i - 1], navDraft[i]] = [navDraft[i], navDraft[i - 1]]; renderNavRows(); markDirty(); } });
    $(".n-down", row).addEventListener("click", () => { if (i < navDraft.length - 1) { [navDraft[i + 1], navDraft[i]] = [navDraft[i], navDraft[i + 1]]; renderNavRows(); markDirty(); } });
    $(".n-del", row).addEventListener("click", () => { navDraft.splice(i, 1); renderNavRows(); markDirty(); });
    box.appendChild(row);
  });
}

const saveMenu = oneSave(async () => {
  try {
    await api("PUT", "nav", { nav: navDraft });
    setDirty(false);
    await refresh();
    toast("Saved");
  } catch (e) { toast(e.message, "bad"); }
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
function readSettings() {
  return {
    title: $("#s-title").value, tagline: $("#s-tagline").value, description: $("#s-description").value,
    footer: $("#s-footer").value, author: $("#s-author").value, lang: $("#s-lang").value,
    url: $("#s-url").value, rss: $("#s-rss").checked, sitemap: $("#s-sitemap").checked,
    image: $("#s-image").value, twitter: $("#s-twitter").value, noindex: $("#s-noindex").checked,
    secure: portalRead(),
    frame: frameRead(),
    text: textRead(),
    brand: brandRead(),
  };
}

async function openSettings() {
  view = { type: "settings" };
  $("#left").innerHTML = SET_TPL.replace("PORTALBOX", brandFieldset() + textFieldset() + portalFieldset() + frameFieldset());
  portalWire(markDirty);
  frameWire(markDirty);
  textWire(markDirty);
  brandWire(markDirty);
  const s = S.site;
  $("#s-title").value = s.title; $("#s-tagline").value = s.tagline; $("#s-footer").value = s.footer;
  $("#s-author").value = s.author; $("#s-lang").value = s.lang;
  $("#s-description").value = s.description || "";
  $("#s-url").value = s.url || ""; $("#s-rss").checked = !!s.rss; $("#s-sitemap").checked = !!s.sitemap;
  $("#s-image").value = s.image || ""; $("#s-twitter").value = s.twitter || ""; $("#s-noindex").checked = !!s.noindex;
  const addr = () => {
    const base = ($("#s-url").value.trim().replace(/\/+$/, "")) || "your-site-url";
    $("#s-rss-addr").textContent = base + "/rss";
    $("#s-sitemap-addr").textContent = base + "/sitemap.xml";
  };
  addr();
  descCount("s-description");
  $$("#left input, #left textarea").forEach((i) => {
    i.addEventListener(i.type === "checkbox" ? "change" : "input", () => { addr(); descCount("s-description"); markDirty(); });
  });
  $("#s-save").addEventListener("click", saveSettings);
  renderSide();
  renderPreview();
}

const saveSettings = oneSave(async () => {
  try {
    await api("PUT", "settings", readSettings());
    setDirty(false);
    await refresh();
    toast("Saved");
  } catch (e) { toast(e.message, "bad"); }
});

/* ---------- top bar actions ---------- */
function themeLabel() {
  $("#b-theme").textContent = document.documentElement.getAttribute("data-theme") === "dark" ? "Light mode" : "Dark mode";
}

function toggleTheme() {
  const next = document.documentElement.getAttribute("data-theme") === "dark" ? "light" : "dark";
  document.documentElement.setAttribute("data-theme", next);
  try { localStorage.setItem("sitegen-theme", next); } catch (e) { /* ignore */ }
  themeLabel();
}

async function act(name) {
  if (name === "theme") { toggleTheme(); return; }
  if (name === "quit") {
    if (!(await guard())) return;
    await api("POST", "quit");
    document.body.innerHTML = "<p style='padding:40px;font:16px system-ui'>SiteGen has stopped. You can close this tab.</p>";
    return;
  }
  await go(async () => {
    if (name === "add-page") {
      const title = window.prompt("Page title");
      if (!title || !title.trim()) return;
      const r = await api("POST", "pages", { title: title.trim(), kind: "page" });
      await refresh();
      await openPage(r.slug);
    } else if (name === "blog") { await openPage((await ensureKind("blog", "Blog")).slug); }
    else if (name === "about") { await openPage((await ensureKind("about", "About")).slug); }
    else if (name === "privacy") { await openPage((await ensureKind("privacy", "Privacy policy")).slug); }
    else if (name === "add-post") { await openPost(null); }
    else if (name === "css") { await openCss(); }
    else if (name === "menu") { await openMenu(); }
    else if (name === "settings") { await openSettings(); }
    else if (name === "publish") { await openPublish(); }
    else if (name === "switch") { await chooseFolder(); }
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
  if (!r.available) path = window.prompt("Folder path for your site", (S && S.folder) || (inputEl && inputEl.value) || "");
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
  await openPage("index");
}

$$("#top [data-act]").forEach((b) => b.addEventListener("click", () => act(b.dataset.act)));

document.addEventListener("keydown", (e) => {
  if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === "s") {
    e.preventDefault();
    if (view.type === "page") savePage();
    else if (view.type === "post") savePost(view.status === "published");
    else if (view.type === "css") saveCss();
    else if (view.type === "menu") saveMenu();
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
    ap = argparse.ArgumentParser(description="SiteGen: local static site generator with a markdown editor and live preview.")
    ap.add_argument("folder", nargs="?", help="site folder to open (created if it does not exist)")
    ap.add_argument("--port", type=int, default=8765, help="port for the local editor (default 8765)")
    ap.add_argument("--no-browser", action="store_true", help="do not open a browser tab automatically")
    args = ap.parse_args()

    if args.folder:
        try:
            r = open_site(args.folder)
            if r.get("needs_confirm"):
                print("That folder has files SiteGen did not create. Open it from the editor to confirm.")
        except ApiError as e:
            print("Could not open folder:", e)
    else:
        last = last_folder()
        if last and (Path(last) / META_DIR / "config.json").exists():
            try:
                open_site(last)
            except Exception as e:  # noqa: BLE001
                print("Could not reopen the last site:", e)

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
    print("SiteGen is running at %s (Ctrl+C to stop)" % url)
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
