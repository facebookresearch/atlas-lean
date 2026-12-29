# Blueprint format

Autoform reads a blueprint, a folder of Markdown pages, as a graph of results and what each
one needs. Every Markdown file below `blueprint/roadmap/` is an article, one node of that
graph. A `README.md` is its folder's article and contains the articles below it: an article's
parent is the nearest `README.md` above it, at any depth. An article's ID is its path below
`roadmap/` without `.md`, a `README.md`'s is its folder's path, and the root's is `roadmap`.

`autoform move` changes the ID and keeps the `article_id`. Its `--json` plan,
`autoform-move-plan/v1`, has `schema`, `dry_run`, `old`, `new`, `node_ids` and
`renamed` (lists of `from` and `to`), `edited`, `warnings` and `claims`
(`checked` or `not checked`), with paths below the blueprint.

## Articles

The page holds the mathematics; an [annotation](links.md) records the facts checked about it.

```markdown
# Separating hyperplane theorem

State the intended result here.

## Depends on

- [Convex set](convex.md)

## Proof depends on

- [Supporting hyperplane](supporting-hyperplane.md)

## Sources

- [Chapter 2](../../sources/convexity.md#separation)

## Proof sketch

Explain the proof here.
```

Links under three headings relate the article to others. They resolve relative
to the article and must name another roadmap article:

- `## Depends on`: what the article needs to be *stated*. Every formalizable
  article needs this section, even with nothing to link.
- `## Proof depends on`: what only its *proof* needs.
- `## Informally uses`: what the source's proof cites but the Lean proof need
  not use. Status never counts these links, and a bad one only warns.

Other links are navigation or citations. A link in a code block, an HTML comment
or raw HTML counts nowhere.

The first H1 is the title. The statement, which `autoform audit` checks and the published
theorem box shows, is the text up to the first `##` heading, without the title, so a proof
sketch needs its own section. Deeper headings do not end the statement. A title written
below a `##` section ends that section and resumes the statement.

Close every code fence with its own bare line of the same character, length and indent,
and every HTML comment. Left open, a fence can hide later articles on a chapter page, and
a comment, even one in an indented code block, hides every later heading and dependency
link. `check` warns about both, except a comment opened in code.

A container's prose is the book's exposition. A list item that only links a formalizable
leaf places its statement there in the published chapter; the others follow at the end.
Keep the root article a short preface and table of contents.

## Areas and navigation

`area` names a mathematical area, such as `Geometry & Topology`, by which the
project map and Contents group chapters; on a leaf it is only a label.
`blueprint/atlas.json` can assign areas to node IDs instead. An article's own
`area` wins, then the first area that lists it:

```json
{"schema":"autoform-atlas/v1","areas":{"Geometry & Topology":["topology","geometry"]}}
```

`navigation` gives a container's role on the site, which never changes identity,
containment, readiness or edges:

- `topic` (the default): a mathematical subject or coherent group of results.
- `collection`: an organizational collection, such as a library. Its parent's
  overview shows its children in its place and draws no edge to it, so depend on
  an article inside it.
- `transparent`: a generated pagination or range container, flattened the same
  way. The outline and breadcrumbs leave out both kinds.
- `source`: a book or other source corpus.
- `module`: one Lean source module and its declarations.

## Module catalogs

`catalog: module` marks a leaf that inventories one existing Lean module. It is
never a target or a task, records no `declaration` or `mathlib*` fact, and links
its declaration ledger, a page under `blueprint/sources/`, from `## Sources`.

Its `lean` names every public declaration the module writes that the
[Lean index](validation-and-audit.md#the-lean-index) reads. The ledger holds the
rest: names Lean generates, such as constructors, derived or unnamed instances
and `@[simps]` results, and declarations the index cannot see. A structure field
may go in either; a `private` name never goes in `lean`.

A catalog may record `statement: formalized` and `proof: formalized` once the
whole module has been checked. No command can tell that a name is missing.

## Implementation notes

`blueprint/.implementation-notes/<node id>.md` holds details of an article's Lean work,
such as the library declarations it uses. A folder article's note is `<folder>.md`, the
root's `roadmap.md`, and one named `<article_id>.md` is read too. Render never publishes
the folder, and `autoform move` renames a note with its article.

Delete a leaf's note once its article is proved. For a container, count the formalizable
leaves and the `not_ready` leaves below it, never catalogs: delete its note once there is
at least one and all are proved. `audit` reports a note kept past that point.

A claim on a leaf covers its note while work is in progress. Otherwise anyone may delete a
stale note. If its article is gone, first move anything still useful to another article's note.

## Assertions and derived status

Record a fact in the article's [annotation](links.md), once a person or an agent has verified
it. The names below are those Autoform's messages use, not lines to paste into the article:

- `declaration`: the intended Lean command, such as `theorem`, `def`,
  `structure` or `instance`. It marks a formalizable leaf; containers and
  exposition have none. One that introduces data has no separate proof to give,
  whatever its modifiers (such as `noncomputable`); an `axiom` still has one.
- `article_id`: the durable identity, `af_` and 24 lowercase hex digits, which
  `autoform task list` requires on unfinished formalizable leaves.
- `lean`: the declaration name or names that discharge the article, starting with
  the one that takes the [credit](validation-and-audit.md#warnings).
- `statement: formalized`: the Lean statement exists and compiles. Requires
  `lean`.
- `statement: retracted`: a revision retracted the statement, but `lean` still
  names the old declaration, which stays in the build until the article is
  restated. Requires `lean`; invalid with `proof: formalized` or
  `mathlib: true`.
- `proof: formalized`: the Lean proof compiles. Requires
  `statement: formalized`. Where the project allows [open
  statements](open-statements.md#open-statements) it may rest on some; only the
  derived `fully_proved` means complete and `sorry`-free.
- `mathlib: true`: the article restates what `mathlib_declaration` names, which
  `audit` requires. `mathlib_file` is the Mathlib file that declares it, as a
  portable relative path. [Pinned name lists](pinned-names.md) let `check` look
  the names up.
- `origin`: `cited` for a direct source target, which needs a link under
  `## Sources`; `bridged` for a result introduced between source targets;
  `background` for prerequisite mathematics.
- `not_ready: true`: needs more blueprint work before it can be attempted.
- `discussion`: the issue number or URL where the article is discussed.
- `review_approved`: `sha256:` and the hash of the complete review surface
  someone approved. It shows that surface is unchanged, not who approved it.
- `area`, `navigation` and `catalog`, described above.

Four settings stay in frontmatter instead, the first three in
`roadmap/README.md`:

- `open_statements: allowed`: a theorem's statement may land with a `sorry`
  proof. Absent or `forbidden` keeps the strict policy.
- `tracks_lean: false`: the project writes no Lean, so the site shows no Lean
  progress.
- `coverage_list_limit: 50`, the default: how many statements the coverage page
  lists under a row that keeps its evidence before it counts the rest.
- `published: false`, in the `README.md` of a folder below `roadmap/` or
  `sources/`: the site and the publication hash leave out the folder and
  everything in it. Below `roadmap/` it is still validated, `check` fails on a
  published article that links into it, and `audit` and `render` on coverage
  evidence that does.

Everything else is derived from the graph on every run, so it cannot go stale:

- `can_state`: every statement prerequisite is stated and every proof
  prerequisite is proved. Under the open policy a theorem waits for no proof
  prerequisite, and a definition, whose body is its proof, only for them to be
  stated.
- `can_prove`: stated, every statement prerequisite is stated, and every proof
  prerequisite is proved (strict policy) or stated (open policy).
- `proved`: the article records `proof: formalized`, is a stated definition, or
  is in Mathlib.
- `fully_proved`: proved, and every prerequisite is fully proved, recursively.
- `defined`: a definition that is written but rests on unfinished work; one that
  rests on an open statement is `conditional` instead.
- `conditional`: proved, but the proof rests on an open statement it reaches
  through its dependencies; open policy only. A proved dependency passes on
  everything it reaches, and an open one itself and what its statement
  prerequisites reach.

## Coverage

`coverage/README.md` is the machine-checked record of what the roadmap covers:
one `Area | Coverage | Evidence` table, with one disposition per row.

- `MAPPED`: still needs one of the others; `audit` fails until no row has it.
- `DECOMPOSED`: links source-grounded declaration articles, directly or through
  an article that contains them.
- `INVENTORIED`: exact source accounting; links `catalog: module` articles the
  same way. Every catalog needs such a row.
- `DEFERRED` and `OUT`: an explicit later milestone, or an exclusion.

Area labels must differ, but one source area can have two rows, such as
`Repository inventory / Algebra` and `Mathematical exposition / Algebra`.

The table is read as the site publishes it and fails closed. Write it with outer
pipes and a blank line above, outside comments, code blocks and `hidden`
elements, and put nothing between its rows. Evidence must show the reader some
text, so a lone code span, an empty link or a
[placeholder](validation-and-audit.md#statement-text) is rejected. `DECOMPOSED`
and `INVENTORIED` evidence needs an inline link to a roadmap article, and every
local link must resolve, fragments included.

`coverage.complete`, in the audit's JSON and `publication.json`, means only that
no declared row is `MAPPED`. It does **not** claim that the rows cover the whole
source, nor that linked articles are formalized or proved.

Progress counts leaves with a `declaration`, never a catalog. A `not_ready` leaf
also holds the containers above it open, and a target that depends on a catalog
still waits for it.
