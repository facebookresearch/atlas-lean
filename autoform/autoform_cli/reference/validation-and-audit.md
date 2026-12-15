# Autoform validation and audit

## Validation

`autoform check` rejects cycles between authored articles, missing targets,
escaping paths, symbolic links under `roadmap/`, self-dependencies, missing H1
titles, unsupported frontmatter keys and unrecognized setting values. With
`--lean-root`, it also fails on a `lean:` name absent from the sources or
defined more than once in them. Only the article graph must be acyclic: project,
chapter, and scope maps may relate two containers both ways.

Hidden paths, those with a part starting with `.`, are no part of the roadmap:
under `roadmap/` they hold no articles, need no chapter page, and may be
symbolic links, such as an editor's lock file. A dependency on a hidden page,
or one that steps through a hidden folder and back out, fails naming the hidden
path. A `## Sources` link to a local path must name an existing file inside the
blueprint that opens as written, with no hidden part, even one its `..` steps
leave again; a directory, an invalid path or URL, or a symbolic link loop
fails, and `audit` requires the same. Under `sources/`, a hidden note passes
`check` with a warning instead and `audit` still reports it: only a repository
link reaches it, so it must be committed. A `## Sources` link to a view
generated at the blueprint root, such as `dependencies.md` or `structure.md`,
fails too, and `audit` and render reject coverage evidence that names one.

These pass `check` with a warning:

- A `## Sources` link with another scheme or a network location; work and
  search leave it out, and `audit` checks fragments and fails such links.
- A `mathlib_file` that is not a portable relative path; search reports null.
- A fact in an article's frontmatter, which `check` does not read: one warning
  counts such articles and names the command that moves them; render refuses.
- A byte-order mark at the start of an article that otherwise loads: frontmatter
  on its first line is read as text, so its keys are ignored. One that hides the
  article's H1 title fails `check`, as a missing title.
- A `declaration` on a container article, which nothing counts or schedules;
  `audit` reports it as `formalizable-container`.
- A `declaration` whose command, after modifiers such as `noncomputable`, is
  none of `abbrev`, `axiom`, `class`, `corollary`, `def`, `definition`,
  `example`, `inductive`, `instance`, `irreducible_def`, `lemma`, `opaque`,
  `proposition`, `structure` and `theorem`: render captions it as written,
  capitalized, or "Node" if blank, and `audit` skips its Lean kind check.
- A bad link earlier versions missed, such as a wrapped one, counts no edge.

`check` also warns, naming the file and the line, about markup a published page
could use to run script or pass for the site's own markup; each warning says
how to fix it. It reads every page the site publishes, as `render` publishes
it, the landing page, `coverage/README.md`, and source notes included. None of
it fails `check` or stops `render`, which publishes such a page, or such a
statement in its box, as typed (every character escaped in one preformatted
block under a note; a flagged landing page shows only its title and opening
sentence, as text) until the warning is fixed. It warns about raw HTML (a tag,
a character reference, an unclosed comment, or anything the site's Markdown
would pass through as HTML; a complete `<!-- ... -->` comment outside code is
left out of the page, and a reference a browser shows as typed, such as the
`&D;` in `R&D;`, is fine); a link, an image, or a link definition, used or not,
to anything but the site's own pages or an `http:`, `https:`, or `mailto:`
address, in any case, unless shown in code; an attribute list (the braces of a
code fence may only name its language, as in ```` ```{.lean} ````, and options
such as `title` or `linenums`); a code fence Autoform or the site reads as left
open where an article, a statement, its notes, or a stretch of a chapter ends;
and a list nested hundreds of levels deep, past what the site's converter reads.

`check` also warns about a formula that defines a command or uses one the site
turns off ([MathJax](site.md#mathjax) lists them), and about a quote in a
link's destination that the site reads as the start of a title; the page is
published as written. Put the project's notation in `blueprint/tex-macros.json`.

`check --no-site-warnings` leaves these warnings, and what would stop `render`,
to `render`, which prints the same.

Lean indexing reads the whole Lean root or nothing. It stops with an error when
an entry it must read cannot be read safely: a `.lean` file that cannot be read,
a folder that cannot be listed or searched, a `.lean` entry that is a symbolic
link or a special file (editor lock links named `.#*.lean` are skipped), or an
unreadable `manifest.json` or `publication.json` below the root, in any folder
the walk enters, even one of unrelated files; other files are never read. To
clear a stop, fix the permissions, or move the entry out of the Lean root or
into a folder every command skips: `.direnv`, `.git`, `.lake`, `.obsidian`,
`.trash`, `.venv`, `build`, a skeleton or review packet output folder, or a
folder below the root that holds a `.git` entry or a complete
`publication.json`, such as a rendered site or the `mkdocs` copy of one. There
is no command-line option to exclude other folders. These names match in any
letter case, `build` only in lowercase; the `.lean` suffix must match exactly,
so `A.LEAN` is not indexed. `render` without `--lean-root` uses the blueprint's
parent folder as the Lean root. A command that indexes during a `render` skips
the site being written, but one that indexes while `mkdocs build` runs can read
the site's copies before its `publication.json`, so rerun it after the build.
When Lean inputs keep changing, indexing retries and then fails naming the
changed paths relative to the Lean root. Skipped folders and files other than
`.lean` sources may change during a capture.

Within each file, up to an `#exit` line, the index records the declarations
written with `theorem`, `lemma`, `def`, `abbrev`, `instance`, `structure`,
`class`, `inductive`, `opaque`, `axiom`, `irreducible_def`, Batteries' `alias`,
and Batteries' wanted commands `theorem_wanted`, `proof_wanted`, `def_wanted`,
and `instance_wanted`, which state a result whose proof or construction is
deferred. The command may follow `@[...]` attribute lists and the modifiers
`public`, `private`, `protected`, `noncomputable`, `partial`, `unsafe`,
`scoped`, and `local`; a declaration behind any other modifier, such as `meta`
or `nonrec`, is not indexed, and neither is an unnamed `instance` or
`instance_wanted`. `_root_.X` is recorded as `X`. `alias b := a` records `b`,
and `alias ⟨mp, mpr⟩ := a_iff` each of its names that is not `_`; the `:=` must
be on the alias's line, and the target on that line or the next nonblank one.
A `structure` or `class` also records the fields it declares, indented under
it, after `where` (or `:=`), and each parent it names (`extends toA : A`), as
`Structure.field`, the projection Lean defines; a field that only gives a
default, `x := v` or `(x := v)`, counts only when the structure extends
nothing, since it may set an inherited field. A field is private when it or
its structure is, and protected when it is. The index reads no constructor,
recursor, unnamed parent's projection or inherited field; for such a name
directly under a project type, a declaration article's `check --lean-root`
error gives the type's `path:line`. `audit` takes a field as a one-line `def`
or theorem, elaborated under its structure's limits.

A name declared once has that declaration, even a private one. A name declared
more than once has the one declaration that is neither `private` nor a wanted
command (Batteries elaborates each into a private placeholder). With two or
more public declarations (a file no library builds counts too), or only private
and wanted ones, the name has none: `check --lean-root` fails with
`declaration defined more than once`, `render` warns (`--require-declarations`
exits 1), `audit` reports `lean-target-ambiguous`, `skeleton` leaves it
unresolved, and search reports no `source_file`; each diagnostic lists the
`path:line` of every declaration of the name. `work impact` locates a
compiled constant in its own module's file. The rule sees only indexed
declarations: a public one behind an unindexed prefix such as `open X in`, or
written `«main»` where the article writes `main`, leaves a private one as the
name's only declaration. In a file that starts with `module`, a declaration
outside a `public section` and without `public` is private to Lean but public
to the index, so such a name may be reported as defined more than once where
Lean accepts it, or selected where Lean binds it nowhere outside its file.

## Audit contract

`autoform audit` reports structured findings at blueprint-relative paths. It
checks that no article leaves a code fence open, that formalizable articles are
declaration-sized leaves with statement text and an explicit dependency section,
that asserted Mathlib facts are internally consistent, and that cited work
resolves to local source material without escaping the blueprint. Coverage files
are checked for broken links and explicitly declared gaps. With `--lean-root`,
local declaration names and kinds are checked against the Lean source index,
along with the elaboration limits each target runs under; a `node-too-large`
warning names a node whose resolved `lean:` declarations span at least 200 lines
and at least four times this project's median, each from its first line to the
line before the next declaration. `review_approved` is left to `review check`.

An alias has its target's kind, size, and elaboration limits when the index can
be sure what the target is (`alias_target` in `lean.py`); otherwise it matches
any intent and is measured by its own span and limits. Each name of
`alias ⟨mp, mpr⟩`, and any alias of one, is a theorem whatever its target is.

A wanted target matches the intent its command mirrors: `theorem_wanted` and
`proof_wanted` a `theorem`, `lemma`, `proposition`, or `corollary`,
`def_wanted` a `def` or `definition`, and `instance_wanted` an `instance`. No
wanted target backs a proved article: `lean-target-wanted` reports one named,
directly or through an alias, by an article that records `proof: formalized` or
`mathlib: true`, or by a definition that records `statement: formalized`, since
a stated definition counts as proved. One behind an open statement warns, since
no dependent can cite it. A placeholder carries no `sorry`, so no `sorry` check
catches one. The generated verify workflow's kernel-trust audit passes a `lean:`
name that resolves only to a root-package placeholder, or a public alias of one,
only for an article the assumption contract records as `stated`, `can_prove`,
`can_state`, `planned` or `not_ready`; any other state fails. Any other
`private` declaration is reported as not a declaration of the Lean build.

### Warnings

A warning never fails the audit: `clean` and the exit status depend on findings
alone. The text output prints a `warning: <path>: <code>: <message>` line for
each, after the errors. `--json` lists them, sorted by `article_path` and
`code`, as `warnings`, each with a `message` and `declarations`, one per
affected declaration and setting with its `name`, `option`, `value`, `location`
(the `set_option` as `path:line` relative to the Lean root), and `scope`
(`file`, `section`, `declaration`, or `proof`), sorted by name. The catalog
limit warnings under [Elaboration limits](#elaboration-limits) fill
`declarations`; the others leave it empty: `atlas-omission`, at `atlas.json`,
names what loading ignored there; `invalid-pinned-list` the same for the
[pinned name lists](pinned-names.md); `decomposed-without-declaration`, at
`coverage/README.md`, names a `DECOMPOSED` row's links that reach no declaration
leaf; `duplicate-lean-target`, at each target, names the others taking the same
credit; `node-too-large`, at the node's article, gives its span against the
median; `invalid-implementation-note`, at the note or folder, and `site-heading`,
at the article, give `check`'s warning, the latter on a page shown as typed too.
`site-reading`, at a coverage page, names a link judged otherwise from 0.9.0. A
broken link earlier versions missed warns under its finding's code instead, and
an open statement's wanted target under `lean-target-wanted`. A target (a leaf
carrying `declaration:`) recording `statement: formalized` takes progress credit
for its first `lean:` name, and a `mathlib: true` one Mathlib credit for its
first `mathlib_declaration` name, compared as Lean names: `_root_.` and `«»`
quoting drop out, and `«x.y»` stays one component. Later names, catalogs,
containers and a target recording neither take no credit.

### Structure

`missing-chapter-article` reports a directory directly under `roadmap/` that
holds articles but names no chapter, so its pages would attach to the roadmap
root. Deeper ones, such as `definitions/` and `theorems/` buckets, are exempt.
`overfull-container` reports a mathematical article with more than 24 direct
children. A roadmap root whose children are all chapter pages may hold 64; one
root-level leaf returns it to 24. A `navigation: module` page may hold 120.

The audit warns, without failing, with `map-overwide` at a folder article
with more than 30 parts directly below it in the project map, which shows them
in generated groups titled as pages of it (render reports the same level). A
folder article is a part of the map unless its navigation is `collection` or
`transparent`, which lends the parts below it to the part above it; the
roadmap root is not counted, as the map groups its parts by area first.

### Elaboration limits

With `--lean-root`, the audit reads the `maxHeartbeats`,
`synthInstance.maxHeartbeats`, and `maxRecDepth` settings each resolved `lean:`
target is elaborated under, including a catalog's. For a declaration article,
`lean-target-unbounded-limit` reports a target with no heartbeat limit: a
`set_option maxHeartbeats 0` or `set_option synthInstance.maxHeartbeats 0` in
force at the declaration or inside its proof. `lean-target-unscoped-limit`
reports a target whose raised limit comes from a file- or section-wide
`set_option`. A raised limit put on the declaration itself with
`set_option ... in` is not reported. The pass is lexical: it follows
`namespace`, `mutual`, `end`, and `section` nesting, including
`noncomputable section` and `@[expose] public section`, and treats a more
deeply indented `set_option` as part of the proof above it.

A catalog's declarations get the same two checks as [warnings](#warnings), at
most one per catalog and code: `catalog-unbounded-limit` and
`catalog-unscoped-limit`. The message counts the affected declarations against
all those the catalog's resolved names reach, names the options, locates the
first `set_option`, and says to change existing code only on request and that a
finite limit, or for an unscoped one `set_option X N in` on the declarations
that need it, must pass a rebuild. A name that does not resolve is a
`lean-target-not-found` or `lean-target-ambiguous` finding and is not counted.

### Statement text

A formalizable article must state its result in prose a reader sees. At most
one of three findings reports a statement that does not, checked in this order:

- `missing-statement-text`: the statement has no prose outside code blocks, HTML
  comments, and lines that hold only a `#` heading, such as `### Setting`.
- `empty-statement-text`: the published prose has no letter or digit, as with a
  hidden element, a horizontal rule, an image, a link with no text, or a heading
  that is underlined, quoted, or in a list item.
- `placeholder-statement-text`: every word is one of `pending`, `placeholder`,
  `todo`, `tbd`, `unknown`, or the statement opens with one of them followed by
  a colon, an em dash, `--`, or a hyphen or en dash and a space, as in
  `TODO: state it`, so `Unknown-variance` is a word.

The prose is read as the site publishes it, without headings, code blocks, and
diagrams; inline code and mathematics count, but `check` and render warn, in one
line, about statements showing code. A status word that begins a sentence
passes, and so does a marker followed by other punctuation or none; both are
left to review. A reference-style link whose definition sits in a later section
is read without it. Coverage evidence meets the same placeholder rule.
