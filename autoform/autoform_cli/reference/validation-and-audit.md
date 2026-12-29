# Autoform validation and audit

`autoform check` tests whether the blueprint is a valid graph and, with `--lean-root`,
whether the Lean names in it exist. `autoform audit` also checks what the articles contain,
the [coverage](blueprint-format.md#coverage) table and, with `--lean-root`, each named
declaration's kind and limits. Their messages name the file, the problem and usually the
fix; this page gives the rules. A clean audit does not mean that every result is proved.

## Validation

`autoform check` fails on a cycle between articles, a missing or escaping target, a
self-dependency, a symbolic link under `roadmap/`, a missing title, an unsupported
frontmatter key or value, a folder directly under `roadmap/` that holds articles but no
`README.md`, and a link from a published article into a roadmap folder marked
[`published: false`](blueprint-format.md#assertions-and-derived-status). With `--lean-root`,
it also fails on a `lean` name [the index](#the-lean-index) does not resolve. Only the
article graph must be acyclic: maps may relate two containers both ways.

A path with a part starting with `.` is hidden, so a dependency on it, or through it, fails.
A local `## Sources` link must open a file inside the blueprint that is neither hidden nor a
view render generates, such as `structure.md`. A hidden note under `sources/` only warns,
but must be committed, since only a repository link reaches it.

Warnings do not change the exit status, so two effects are easy to miss. A broken link that
wraps across lines counts no edge. And a `declaration` only warns when its command, after
any modifiers, is none of `abbrev`, `axiom`, `class`, `corollary`, `def`, `definition`,
`example`, `inductive`, `instance`, `irreducible_def`, `lemma`, `opaque`, `proposition`,
`structure` and `theorem`: render captions it as written, and `audit` skips its kind check.

`check` also reads each page as `render` would publish it, and warns about markup that could
run script or pass for the site's own: raw HTML, character references, attribute lists,
fences left open, and links to anything but the site's own pages and `http:`, `https:` or
`mailto:` addresses. Until it is fixed, `render` shows that page, or that statement in its
box, as typed. A complete HTML comment outside code is fine, and left out of the page.
`--no-site-warnings` leaves these warnings to `render`.

### The Lean index

`--lean-root` reads the whole Lean root or nothing: it stops on a file or folder
it cannot read, and on a `.lean` entry that is a symbolic link or special file.
Fix the permissions, or move the entry out of the root or into a folder every
command skips: `.direnv`, `.git`, `.lake`, `.obsidian`, `.trash`, `.venv`,
`build` (in lowercase only), a folder with its own `.git`, a rendered site, or a
skeleton or review packet. No option excludes others. `render` without
`--lean-root` reads the blueprint's parent folder. A command that runs during
`mkdocs build` may index the site's copies, so rerun it.

The index is a lexical scan, up to any `#exit`, for `theorem`, `lemma`, `def`,
`abbrev`, `instance`, `structure`, `class`, `inductive`, `opaque`, `axiom`,
`irreducible_def`, Batteries' `alias`, and its wanted commands, which defer a
proof or construction: `theorem_wanted`, `proof_wanted`, `def_wanted` and
`instance_wanted`. Only attribute lists and the modifiers `public`, `private`,
`protected`, `noncomputable`, `partial`, `unsafe`, `scoped` and `local` may come
first, so it misses a declaration behind `meta`, `nonrec` or `open X in`, and an
unnamed instance.

A structure's own fields and named parents are indexed as `Structure.field`.
Inherited fields, constructors, recursors and other names Lean generates are
not. For one directly under a project type, the `check` error gives the type's
`path:line`: put the type in `lean`, and the name in the article's
[implementation note](blueprint-format.md#implementation-notes).

A name declared once resolves, even if `private`. One declared more than once
resolves to its only declaration that is neither `private` nor a wanted command.
If there is none, or more than one, even in a file no library builds, `check`
and `audit` fail, `render` warns (`--require-declarations` fails) and search
gives no file. In a file that starts with `module`, the index takes every
declaration not marked `private` as public, so it may report a duplicate that
Lean accepts.

## Audit contract

`autoform audit --json` writes `clean`, `coverage` (null without a valid
[contract](blueprint-format.md#coverage), else its `entries`, `counts`,
`complete` and hash), `findings` (`article_path`, `code`, `reason`) and
`warnings` (`article_path`, `code`, `message`, `declarations`), both sorted by
path and code. Paths are relative to the blueprint. Beyond what fails `check`, it
reports:

- a formalizable article or module catalog that is no leaf;
- a formalizable article without [statement text](#statement-text) or a
  `## Depends on` section, and a `cited` one without a source;
- a leaf that records Lean or Mathlib facts but no `declaration`, and
  `mathlib: true` without a `mathlib_declaration`;
- a `## Sources` link with a broken fragment, or a scheme other than http(s),
  and a catalog without a ledger;
- a missing or invalid coverage table, a broken coverage link, and a row still
  `MAPPED`;
- an unclosed fence, and an implementation note whose article is proved;
- with `--lean-root`, a `lean` name that is deprecated or is not of its
  `declaration`'s kind, and [elaboration limits](#elaboration-limits).

A module catalog needs no `declaration`. Its names are not checked for
deprecation, kind or size, and their limits only warn.

An alias has its target's kind, size and limits when the index can tell the
target, and otherwise matches any kind; each name of `alias ⟨mp, mpr⟩` is a
theorem.

A wanted command has the kind it mirrors but backs no proved article:
`lean-target-wanted` reports one named, directly or through an alias, by an
article that records `proof: formalized` or `mathlib: true`, or by a stated
definition. Its placeholder has no `sorry`, so no `sorry` check catches it. The
generated verify workflow accepts it only behind an article not yet proved.

### Warnings

Warnings never change the exit status. `declarations` is empty except for the
catalog limits, where it gives each declaration's `name`, `option`, `value`,
`location` (the `set_option`'s `path:line`, relative to the Lean root) and
`scope` (`file`, `section`, `declaration` or `proof`).

- `atlas-omission`, `invalid-pinned-list`, `invalid-implementation-note`:
  `check`'s warnings about `atlas.json`, a pinned name list or a note.
- `site-heading`, `site-reading`: a heading, or a coverage link, that the site
  reads otherwise than Autoform.
- `decomposed-without-declaration`: a `DECOMPOSED` row's links that reach no
  declaration article.
- `duplicate-lean-target`: articles that take credit for the same declaration. A
  leaf with a `declaration` takes credit for its first `lean` name once it
  records `statement: formalized`, and for its first `mathlib_declaration` name
  when `mathlib: true`. Later names, catalogs and containers take none.
- `lean-target-wanted`: an open statement behind a wanted command, which no
  dependent can cite.
- `node-too-large`: an article whose Lean spans at least 200 lines and four
  times the project's median.
- `map-overwide`: see [Structure](#structure). `catalog-unbounded-limit` and
  `catalog-unscoped-limit`: see [Elaboration limits](#elaboration-limits).

### Structure

`overfull-container` reports an article with more than 24 direct children. A
roadmap root whose children are all chapter pages may hold 64, and a
`navigation: module` page 120.

`map-overwide` warns about a folder article, other than the root, with more than
30 parts directly below it in the project map, which then groups them. The parts
are its folder articles, but a `collection` or `transparent` one gives way to
its own parts.

### Elaboration limits

With `--lean-root`, the audit reads the `maxHeartbeats`,
`synthInstance.maxHeartbeats` and `maxRecDepth` in force at each `lean` name.
`lean-target-unbounded-limit` reports a heartbeat limit of `0`, at the
declaration or inside its proof; `lean-target-unscoped-limit`, a raised limit set
for a whole file or section. A finite limit on the declaration itself, with
`set_option ... in`, is fine.

A catalog lists code that already builds, so there these are only warnings,
`catalog-unbounded-limit` and `catalog-unscoped-limit`: change that code only on
request, and rebuild it.

### Statement text

A formalizable article must state its result in prose, normally
[between its title and the first `##` heading](blueprint-format.md#articles). The audit
reads it as the site publishes it, without headings, code blocks and diagrams; inline code
and formulas count. A statement that fails is one of:

- `missing-statement-text`: only code blocks, comments and `#` headings.
- `empty-statement-text`: no letter or digit is published, as with an image or an empty link.
- `placeholder-statement-text`: every word is `pending`, `placeholder`, `todo`,
  `tbd` or `unknown`, or it opens with one as a marker, as in `TODO: state it`.
  One that begins a sentence passes.

Coverage evidence meets the same placeholder rule.
