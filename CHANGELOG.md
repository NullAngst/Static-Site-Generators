# Changelog

Format: [Better Changelogs](https://github.com/NullAngst/Better_Changelogs)

## 2026.12.23 - Code review, lost text, double saves, publishing and podcast fixes

* SECURITY: Fixed a gap in the Markdown sanitizer, in all five tools. A code span inside a link address, an image title or an HTML tag could add event handlers such as `onclick` to the built page. It matters if you publish Markdown someone else wrote.
* SECURITY: Fixed the SiteForge import following folder names that point outside the site being imported. A crafted settings file could copy `.md` files from elsewhere on your computer into the new site.
* SECURITY: Fixed git publishing in all five tools: unticking **Include the hidden source folder** kept pushing the sources, drafts included. The next publish takes them out of the repository. OLDER COMMITS STILL HOLD THEM, so rewrite the history or start a new repository if that is a problem.
* Fixed ticking **Include the hidden source folder** later on, which did nothing because the folder stayed in `.gitignore`.
* Fixed lost text in SiteForge and SiteGen. Saving a post under a new address, with a canonical URL the tool refused, deleted the post's file and wrote nothing in its place.
* Fixed duplicates in every editor. A double click on Save, or Ctrl+S held down, saved a new item several times and made a copy each time.
* Fixed a refused save leaving part of its changes behind, for the next save to write to disk.
* Fixed text typed while a save was running being marked as saved.
* Fixed a slow preview landing on top of a newer one.
* Fixed SiteForge's menu editor bringing back edits you had discarded.
* Fixed the publish log stopping after 800 lines, in the editor and with `--publish`, so the end of a large publish and the reason for a failure never showed.
* Fixed SiteGen sending nearly the whole site on every publish. It rewrote its pages on each build, so they all counted as changed. Its feed now carries the newest post's date as its build date.
* Fixed SiteGen replacing a `sitemap.xml` you wrote yourself, and stopping with a traceback when its settings file is damaged.
* Fixed git publishing leaving the podcast audio out for good after a move from a separate media host back to the site. If an older version added the line to `.gitignore`, the log now tells you which line to remove.
* Fixed `--publish` getting in the way of an open editor. It deleted an audio upload in progress and the files of a publish already running.
* Fixed replacing an episode's audio while the first file was still processing. The new upload was thrown away.
* Fixed an episode staying on Processing until a restart when something unexpected failed, such as a full disk, and an audio folder on its own disk always failing.
* Fixed silent recordings failing to process.
* Fixed one episode's transcript overwriting another's after a rename.
* Fixed a failed Podcast Index or WebSub ping counting as sent. It goes again with the next publish.
* Fixed feeds that no reader could open because a post held a control character, usually pasted from a terminal or a PDF.
* Fixed `[[wiki links]]` showing up raw in SiteForge's feeds, blog list and episode summaries, and feed items in SiteForge and StoryGen repeating their title as a heading.
* Fixed Markdown in all five tools: addresses with brackets, as in `Foo_(bar)` on Wikipedia, were cut short, `* * *` after a list became a bullet, and two headings could get the same anchor.
* Fixed `[[C# notes]]` and other wiki links to a title with a `#` in it.
* Fixed a Markdown file that is not UTF-8 stopping the whole site from opening, and a byte order mark hiding its `# Title`.
* Fixed imported wiki articles and chapters still pointing at an image's old name when the import had to rename it.
* Fixed a wrong import path on SiteForge's setup screen leaving a half-made site behind.
* Fixed tags and genres keeping their first spelling forever. If no other item uses the tag, your new spelling now wins. Two spellings of one genre also no longer stop StoryGen from saving.
* Fixed **Test connection** refusing a local folder whose parent folders do not exist yet, though a publish creates them.
* Fixed SiteForge listing a homepage set to noindex in the sitemap, a port above 65535 stopping every tool, and the suggested site title on Windows being the whole path.
* Added 22 tests to `tools/selftest.py` for the fixes above. The editor fixes that live in the page's JavaScript were checked in Chromium by hand and have no test here.
* Changed this file from `changes.md` to `CHANGELOG.md`.

Why: A review of all five tools turned up bugs that lost text, repeated posts or published things that were meant to stay private.

## 2026.11.25 - New feature: podcasts, plus security patches and backend fixes

* SiteForge: a fourth module, Podcast. A show page, a page per episode with the browser's own audio player, and an RSS feed with the itunes, content, atom and podcast namespaces that Apple Podcasts, Spotify and every other podcast app read. Podcast can be the homepage and can be served from the site root.
* Show settings: title, author, About the show, language, a primary and a secondary category from Apple's list, explicit, episodic or serial, copyright, owner name and email, artwork, show complete, keep out of directories, locked against imports, up to three support links.
* Episodes: drafts, publishing, scheduled dates, episode and season numbers, full, trailer and bonus types, summaries, episode art, show notes in Markdown, chapters, transcripts and the SEO panel. Each episode's GUID is fixed when it is first saved and never changes.
* Audio: uploads stream to disk outside the editor's lock with a progress bar, up to 2 GB by default and adjustable. The media job probes the file with ffprobe, normalizes loudness to -16 LUFS in two ffmpeg passes, encodes to MP3 or AAC in M4A, and writes tags, cover art and chapters into the file. Without ffmpeg, MP3 and M4A are used as uploaded. A replaced recording gets a new file name, and the old one waits under Unused audio.
* Artwork is checked against Apple's rules (square JPG or PNG, 1400 to 3000 pixels, RGB, no transparency), with or without ffprobe, and Fix artwork writes a 3000 pixel square JPG next to the original.
* Transcripts (.vtt or .srt) go into the feed and onto the episode page as text. Chapters go into a Podcasting 2.0 chapters file, the episode page, the file's tags and Copy for YouTube.
* The feed check runs on every build and holds back Build and publish on a failure unless Publish anyway is ticked. The feed address locks after the first publish; a change that would move it asks first, and the old address keeps a copy of the feed that tells apps to move.
* Publishing: the feed goes out after the audio it points at, a separate media host (rsync, SFTP, FTPS, FTP, a local folder, or rclone for R2, B2 and S3) gets the audio first and is checked over HTTP before the feed is sent, a live check looks at the published audio and feed, Podcast Index is pinged when the feed changed (no key needed), and WebSub is optional. `--publish` builds and publishes from the command line for a cron job.
* Directories: a checklist for Apple Podcasts, Spotify, Amazon Music, YouTube, iHeartRadio, Pocket Casts, Podcast Index and the apps that follow Apple, with the listing addresses becoming subscribe links on the show page.
* Four podcast layouts under Layout and CSS: List, Cards, Spotlight and Archive. They work with every theme and every site layout.
* New tool, PodcastGen (`podcastgen.py`, port 8769, sources in `.podcastgen/`): SiteForge with only the podcast, served from the site root with the feed at `/feed.xml`. It is generated from `siteforge.py` by `tools/make_podcastgen.py`, and its sites import into SiteForge with every address unchanged.
* All four existing tools: the publish code takes optional hooks (hold the publish back, files to send last, folders to leave out, steps before and after), which the podcast uses; the other tools behave as before. rsync can send in two runs, and git takes excluded folders out of the commit.
* All four tools: the editor's preview server streams files instead of reading them whole, answers HEAD requests, and serves byte ranges, so large audio or video files can be scrubbed in the preview.
* All four tools: publishing stages files with hard links in a `staging` folder inside the sources folder instead of copying everything to the system temp folder. It falls back to a copy where links are not possible, and clears anything a crashed publish left behind.
* All four tools: SFTP, FTP, FTPS and the folder method send only files whose size or modification time changed since the last publish to the same target. **Upload every file** in the Publish panel sends them all.
* All four tools: files are written through hidden temporary names, so a publish running while the editor saves can never pick up a half-written file.
* All four tools: **Test connection** for rsync now finds paths that start with `~/`. The path was quoted in a way that stopped the server's shell from expanding `~`, so it always reported MISSING.
* SiteForge and StoryGen: feed items use absolute links and image addresses, as SiteGen's already did. Relative ones broke in feed readers, which resolve them against the post's own address. A `]]>` in a post no longer turns into a literal `]]&gt;` in the feed.
* SiteForge and WikiGen: built pages opened from the editor may run only the generated search.js, named by its exact address, instead of any script file in the site folder.
* SiteForge, WikiGen and StoryGen: **Rescan files** skips symlinked folders and Markdown files, the same rule publishing and importing already follow.
* SiteForge import: an image whose name is already taken by a different file comes over under a new name, and links to it in the imported text are rewritten. Before, it was skipped and the imported text showed the other image.
* New `tools/check_shared.py`, which fails when code the tools share has drifted between copies, and `tools/selftest.py`, which starts each tool in a throwaway folder and tests the preview server, feeds, staging, publishing, the podcast feed, uploads, the media pipeline and the PodcastGen import. A GitHub Actions workflow installs ffmpeg and runs both, plus a compile check and a check that `podcastgen.py` matches `siteforge.py`, on pushes to `main` and on pull requests.

Why: A self-hosted podcast without a hosting service, where directories read a feed this tool builds and the audio sits on your own server or storage. The preview server and publish path had to handle large audio files first, and the once-over before the build found the broken feed links, the rsync connection test and the gap in the preview's script policy.

## 2026.11.01 - UX fixes

* Layouts with a menu down the side get a Hide menu button: WikiGen Classic, Docs, Rail, Portal, Secure portal and Framed; SiteGen Sidebar, Secure portal and Framed; StoryGen chapter pages with the chapter sidebar, Secure portal and Framed; SiteForge's Sidebar site layout, the Classic, Docs and Right sidebar wiki layouts, story chapter sidebars, Secure portal and Framed.
* The button is a CSS checkbox toggle, so it works with JavaScript off. A few lines of inline script remember the choice between pages.
* SiteGen and SiteForge Sidebar layout: the button reads Collapse sidebar and moves the menu into the Classic header on top, so the title and menu stay on the page.
* WikiGen Rail: the rail now uses the theme's sidebar colors with an accent edge instead of the inverted text color, so it matches dark themes. When the rail is hidden, the normal top bar comes back with the site title.
* StoryGen Serial: the header is a light tint of the accent over the theme's header color with an accent rule, instead of a solid accent bar with background-colored text.
* WikiGen and SiteForge Handbook: opening one section dropdown closes the others, and a click outside or Escape closes them. The Book layout's Contents dropdown (StoryGen and SiteForge) behaves the same way.
* WikiGen and StoryGen headers with a logo: the tagline lines up with the title text instead of the top of the logo, and a logo placed above the title is centered over it.

Why: Side menus took space with no way to hide them, the Rail and Serial layouts used inverted colors that clashed with dark themes, Handbook dropdowns stayed open on top of each other, and the top bar went out of line when a logo sat above the title.
