# Cards: the graph's reading level

A statement page states one precise result, usually one Lean declaration.
Readers navigate by larger units. A **card** is such a unit: a **concept card**
(a definition with its basic facts) or a **result card** (a theorem with the
lemmas that serve it). Cards group statement pages and never replace them: the
statement pages keep their annotations, readiness, tasks and status, and every
edge between cards is derived from the edges between their statements.
`scripts/graph/cards.py` checks the cards and derives their data.

Below, a *statement page* (or *leaf*) is any page of `graph/roadmap/` that
is not a folder page. It is *credited* when its annotation names a declaration,
of ATLAS or, through Autoform's Mathlib end, of Mathlib, and *page-only*
(planned) otherwise.

## A card is a folder

A card is a folder whose folder page's annotation carries a card record under
`extensions["org.atlas-wiki"]["card"]`. Either an existing topic or module
folder whose whole content is one idea becomes a card, and nothing moves; or a
new subfolder gathers the pages of one idea, moved in with `autoform move`
(article ids kept, links rewritten) and recorded in the [move
ledger](#move-ledger). A page without an `id` gets one before it moves.

```json
{"subject": [{"type": "generic", "uri": "../roadmap/MeasureTheory/<field>/<topic>/<card>/README.md"}],
 "id": "af_0123456789abcdef01234567",
 "extensions": {"org.atlas-wiki": {"card": {
   "kind": "result",
   "main_article_id": "af_89abcdef0123456789abcdef",
   "importance": "landmark",
   "level": "graduate",
   "supports": ["af_..."],
   "seeds": [{"source": "<collection>", "node": "<its id>", "revision": "<40-hex commit>"}]}}}}
```

| Field | Required | Meaning |
|---|---|---|
| row `id` | yes | The card's identity ([What the tools own](rules.md#what-the-tools-own)). A folder that becomes a card keeps its id; a missing one is minted fresh. |
| `kind` | yes | `concept` or `result`. |
| `main_article_id` | yes | The `id` of the card's main statement. |
| `importance` | yes | `landmark`, `key` or `supporting`, as reviewed. |
| `level` | yes | `undergraduate`, `graduate` or `research`; for filtering only. |
| `supports` | no | Ids of statement pages outside the folder that the card presents, such as shared lemmas. Shown, never counted. |
| `seeds` | no | Provenance of an imported outline record: exactly `source`, `node` and `revision`, a full commit. |

A card credits no declaration: its row has no `object`, `kind`, `status` or held
marker, and no `org.autoform` key but `navigation` and `area`; its folder page
has no frontmatter. A card record goes only on a folder page's row.

The folder page is plain Markdown, with no raw HTML (Autoform would publish the
page as typed text), and has:

- `# Title`: the concept's or the result's name.
- The opening, before the first `##`: the main statement in words, with every
  hypothesis that changes its meaning ([Writing pages](rules.md#writing-pages)),
  or the definition in words.
- `## Idea`: a short explanation for a learner: why it matters, the intuition, a
  proof idea or an example.
- `## Statements`: each page of the folder exactly once, main statement first,
  one top-level list item each that opens with its link,
  `- [title](../page.md)`, with a visible title; text after the link may say why
  the page is there ("used in the proof").
- `## Background` (optional): links to other cards a reader should know first.
  These teaching links never count for readiness, status or derived edges.
- `## In Mathlib` (optional): Mathlib facts with no page of their own, each
  linked to its source line at the pinned Mathlib, with the declaration's name
  as the link's title:
  `[text](https://github.com/leanprover-community/mathlib4/blob/<pin>/<Module/Path>.lean#L<line> "<name>")`.
  The check verifies the link's form and pin; review checks that the line holds
  that declaration.
- `## Sources` (optional): literature, at the precision that has been checked.
- Never `## Depends on`, `## Proof depends on` or `## Informally uses`: a card's
  edges come from its statements, and what a proof cites belongs to the
  statement it proves.

## Identity and membership

- The card is its row `id`, whatever its path; an id is never reused.
- The main statement is a page of the folder with an `id`, and heads no other
  card. Moving the card to an equivalent main statement keeps its id; a main
  statement with different mathematics makes a new card and retires the old one.
- A split keeps the id on the part that keeps the main statement; a merge keeps
  the id of the card whose main statement survives. A retired id is recorded in
  the move ledger with what replaces it.
- A card holds only statement pages, 1 to 24 of them (Autoform's
  `overfull-container` limit). It is a topic folder or a folder inside one,
  never a subject, field or subfield (`scripts/taxonomy.json`) or a `part-NN`
  folder the generator adds, and cards do not nest.
- A statement page's home is its folder when that folder is a card; otherwise it
  is *unassigned*. `supports` is a separate, many-to-many relation; a page never
  supports its own card.
- `sync_wiki.py declarations` never puts a new page inside or below a card: the
  page goes to the card's parent folder and is listed as unassigned for an
  editor. No new page takes the name of a folder or an address the move ledger
  records.

## Status

A card's **headline** is the first state that applies to its main statement:
`stale` (its row names a declaration the Lean no longer has), `held`,
`not ready`, `page only` (a planned page with no kind, which is never a task),
then Autoform's state of the page: in Mathlib, fully proved, proved (not fully),
defined, conditionally proved, ready to prove, stated with its proof blocked,
ready to state, blocked. Its **supporting progress** counts its other
statements, each once, by the same precedence. Readiness and tasks stay
Autoform's.

## Counterparts

A planned statement page, one whose annotation links no Lean declaration, may
record its counterparts: the Mathlib or ATLAS declarations that state its result
or a close form. They go under `extensions["org.atlas-wiki"]["counterpart"]` of
the page's own row, never in the links folder's defaults or a card record, as a
list of one or more records:

```json
"counterpart": [{"mathlib": "<Mathlib name>", "relation": "weaker",
                 "needs": [{"mathlib": "<Mathlib name>"}, {"atlas": "<ATLAS name>"}]}]
```

- exactly one of `mathlib` and `atlas`: the declaration's full Lean name,
  without the `_root_.` prefix;
- `relation`: `same` (it states the page), `stronger` (it implies it), `weaker`
  (the page implies it) or `variant` (a related form, neither);
- `needs` (optional): the other declarations that, with it, give the page's
  statement, each `{"mathlib": name}` or `{"atlas": name}`.

A record has no other key, a list names no declaration twice, and a record's own
declaration is not among its needs. Verify each record clause by clause against
its declaration, at the pinned Mathlib or in the project's Lean, before writing
it. A counterpart is data only: it gives no credit, makes no edge, and changes
no readiness, status or derived data; `needs` lists no prerequisites.
`scripts/graph/cards.py check` verifies the form and the place, not that the
declaration exists or says what the record claims, which is for review.

## Derived data

`scripts/graph/cards.py rollup` writes `build/cards.json` (schema `atlas-cards/v1`), a
build output that is never committed. It runs after `sync_wiki.py lean-facts`,
and only once the strict check below passes; identical inputs give identical
bytes. It holds:

- `commit` and `pages`: the source commit, and each statement page it mentions,
  with its article id, credit, markers, Autoform state, declaration kind and
  card.
- Each dependency's **origin**: `compiled` between two ATLAS-credited pages;
  `planned` from a page-only page, whose dependencies are written by hand;
  `bridge` from an ATLAS-credited page to a Mathlib-credited one; `mathlib`
  between two Mathlib-credited pages. The last two come from the build's Mathlib
  registry ([Mathlib-credited pages](maintaining.md#mathlib-credited-pages)).
- `uses`: card X uses card Y when a statement of X depends on a statement of Y,
  with every such dependency as a witness. The map may have cycles.
- `needs`: X needs Y when X's main statement reaches Y's through statements that
  are no card's main statement, with a walk: `statement_walk` when statement
  dependencies suffice, else `walk`. `needs` is acyclic.
- `clusters`: each group of two or more cards that reach one another through
  `uses`, with one closed walk, `example_cycle`. No edge is dropped.
- `edges`: every dependency out of a card's statement, counted once, by where it
  goes.
- `unassigned`: the statement pages of subjects with cards that no card holds.

## Checks and CI

`python scripts/graph/cards.py check` fails on any breach of the rules above and names
it. Among them: a main statement whose kind does not fit the card (a definition
for a concept card, a theorem for a result card; a Mathlib main fits by whether
its type is a proposition, and a page-only main with no kind is classified by
its editors), and a link to another card's page outside `## Background` other
than to its main statement. It warns about a `## Background` link to a page that
is no card's, a circle of `## Background` links, and an `## Informally uses`
link to a card.

- `--dependencies build/lean-dependencies.json` (the strict check): the
  checkout's dependencies must equal the extraction's, both ways, and the move
  ledger must exist.
- `--registry build/mathlib-registry.json`: the edges that reach
  Mathlib-credited pages must equal the registry's, which must come from the
  same extractor run as the extraction; without it, such edges are errors.
- `--base-ledger`, `--base-links` and `--renames`, given together: the changes
  since the base commit are reconciled with the ledger ([Move
  ledger](#move-ledger)).

```sh
python scripts/graph/sync_wiki.py lean-facts build/lean-dependencies.json --registry build/mathlib-registry.json
python scripts/graph/cards.py moves build/card-moves.json
python scripts/graph/cards.py rollup build/cards.json --dependencies build/lean-dependencies.json \
  --registry build/mathlib-registry.json \
  [--base-ledger <a folder with the base commit's card-moves.jsonl and card-moves.d/> \
   --base-links <its graph/links/> --renames <git diff --name-status -M BASE HEAD -- graph/roadmap>]
```

In CI:

- `check the graph`, required on every pull request and merge group, checks the
  move ledger with `scripts/graph/card_moves.py check`.
- `build the wiki` runs the hook's tests (`scripts/website/test_card_pages.py`), then,
  after `lean-facts` and before render, `moves` and `rollup` on its own checkout
  with the extraction and registry it has just made, each in its own step that
  cannot fail the job ([Reading](#reading)). The website's deployment needs only
  this job.
- `check the cards`, a read-only job after `build the wiki` that uses its
  `blueprint-dependencies` artifact, runs `scripts/graph/test_cards.py` and `rollup`
  with the strict check, keeping `build/cards.json` as the `cards` artifact. On
  a pull request it passes the base commit's ledger and annotations and Git's
  renames since then. It runs only when the website's build runs, never on a
  merge group ([GitHub Actions and
  publication](../infra/website.md#github-actions-and-publication)), and does
  not gate a merge.

## Move ledger

The move ledger records every change that retires an address, one JSON object a
line, never rewritten. Paths are Autoform ids, below `roadmap/` and without
`.md`:

- a moved statement page:
  `{"page": "<old path>", "to": "<new path>", "article_id": "af_..."}`;
- a moved or renamed folder that keeps its id:
  `{"folder": "<old path>", "to": "<new path>", "article_id": "af_..."}`;
- a retired card:
  `{"card": "af_...", "folder": "<its last path>", "replaced_by": "af_..."}`;
- a retired statement page, such as a node an expansion replaces:
  `{"statement": "af_...", "page": "<its last path>", "replaced_by": "af_..."}`,
  where `replaced_by` is the id of the live statement page or folder page a
  reader of the old page should go to.

A folder row moves the folder alone: each page and folder inside it that moves
has its own row. Renaming folder `a` to `b` with its page `a/x` takes two rows,
`a` to `b` and `a/x` to `b/x`; a page later added to `b` needs none. An ordinary
page or annotation change needs no row. Every move since the base needs its row,
a page that moved with its folder included, and every card that stops being a
card, gone or declassified, needs its retirement (a declassified folder may keep
its `id`). One exception: the folder page of an emptied plain folder, one with
no page left below it, may go with no row when the file itself is removed,
nothing else holds its address and the website keeps a route for it; the check
warns where that route leads.

The ledger has two parts:

- `scripts/card-moves.jsonl`, frozen: the rows written before the split. Never
  edit it.
- `scripts/card-moves.d/`: one fragment per change, a regular file named
  `<YYYYMMDDTHHMMSSZ>-<slug>.jsonl` (a UTC stamp, and a slug of lowercase
  letters, digits and hyphens) holding at least one row. A published fragment is
  never edited, deleted or renamed. No part of the ledger is a symbolic link.

The logical ledger is the frozen file's rows, then each fragment's, in byte
order of their names; `python scripts/graph/card_moves.py <revision>` prints it.
`python scripts/graph/card_moves.py new-moves <slug>` starts a change's fragment,
stamped to sort after every fragment the checkout and base hold; write the
change's rows in it in the order they happened. Rows a branch appended to the
frozen file move to a new fragment with `new-moves <slug> --take-appended`.

A row comes after the rows it builds on, such as the move that put an entry at
an address, the retirement that freed it, or, for a move out of an address, the
retirement there whose replacements lead to the entry moving out. Fragments
whose order nothing vouches for must be independent: neither may write what the
other writes or reads. The check names fragments that interact:

- a new fragment that sorts before an interacting fragment of the base: restamp
  it with `python scripts/graph/card_moves.py new-moves --restamp <file>`;
- two new fragments that interact: put their rows in one fragment, in order, or
  land one change first and check the other again on top of it.

A new fragment's stamp is at most an hour past the check's clock. Every chain
must end at a live entry with the id it started with, so that an old address
always leads to its own entry. An address has one owner: the final replacement
of what was retired there may live at it, and move away from it once, by a row
after the retirement. An entry moves into an address once, and nothing goes
round.

`python scripts/graph/card_moves.py check [--base <commit>]` checks the rows alone,
and with `--base` also that the base's frozen file and fragments are unchanged,
the stamp bound and the independence of the new fragments. It reads only the
ledger and Git's tree entries, needs no package and writes nothing.
`check the graph` runs it with `--base` the merge commit's first parent on a
pull request and the group's base on a merge group; a push to `main` checks the
combined ledger alone.

`python scripts/graph/cards.py moves OUTPUT.json [--base <commit>]` also checks each
chain against the annotations and the roadmap as checked out, and that an id
names one entry. Only when the ledger is valid does it write its receipt, schema
`atlas-card-moves/v3`, which binds it to its inputs:

- `commit`, the commit checked;
- `ledger_sha256`: sha256 over each ledger file in logical order, as its path in
  the repository, a NUL, its length in bytes in decimal, a NUL and its bytes;
- `annotations_sha256`: sha256 over each `*.jsonl` file and `_defaults.json` of
  `graph/links/`, in sorted order of name, as its name, a NUL, its length in
  bytes (`-` for a defaults file that is no regular file), a NUL and its bytes;
- `cards`, each card by id with its folder, and `cards_complete`, whether that
  lists every card;
- `replacements`, the live entry each retirement's replacements end at, by id,
  with its kind (`page` or `folder`) and node.

The strict check, given the base's ledger, annotations and renames, also replays
every change since the base: it finds each entry of the base by `id` (else by
address, declaration or Git's rename), replays the new rows in order, and fails
on an entry of the base that is gone with no row moving or retiring it.

## Reading

The website shows each card on its folder page. When `build the wiki`'s rollup
fails, the website shows no card but keeps every moved address, and
`check the cards` reports the error. If the moved addresses cannot be kept, a
later step fails `build the wiki`, on a pull request too, and nothing is
published.

`website/hooks/card_pages.py` keeps the moved addresses only with an
`atlas-card-moves/v3` receipt of the commit being built whose digests match the
ledger and `graph/links/` as they are, and only when every address resolves
to a page the website publishes. It shows card data only from an
`atlas-cards/v1` rollup of that commit that agrees with itself, the website and
the receipt. When it shows neither, every page is byte for byte the page of a
build without it. The build log says what is not shown and why (at INFO, since
`mkdocs build --strict` fails on a warning), and under GitHub Actions so do a
workflow annotation and a line of the job summary.

A card's folder page shows, before its first section, a block with the card's
kind, importance and level; its main statement's [status](#status) and the
progress of its other statements; its `supports`; the cards it uses and that use
it, and the cards it needs and that need it, each with its witnesses or walk;
and its cluster, if any. The block is plain HTML styled by
`website/theme/stylesheets/atlas-cards.css`.

Every address the move ledger retired keeps leading to its page. The hook
replays the ledger backwards from the pages the website publishes: a retired
card's or statement's address leads to where its replacements end, and a gone
folder with no row of its own leads where its nearest enclosing folder led.
Render publishes a statement with a declaration kind in a box at
`<folder>/index.html#<file name>` and one without as `<path>.html`; the ledger
does not record which, so each old address of a statement keeps both routes. The
hook writes:

- on an old folder page that still exists, an element with the old anchor of
  each statement that left it, linking to where it went; an anchor that an
  element of the page has now, such as a heading, stays that element's, and the
  build log reports it;
- at each old `<path>.html` of a statement that moved or was retired, a notice;
- of a retired statement that a statement replaces at its own address, only the
  route that statement does not have while it lives there (the notice if it is
  boxed, the old anchor if it has a page of its own); once it moves away, the
  old address leads to where it went, as a moved statement's does;
- at the page of a gone folder, a notice linking to where it went, with an
  element for each old anchor of its statements, and a notice at its old
  explorer page `dependencies/scopes/<folder>.html`;
- `javascripts/atlas-card-moves.js`, a table of every old address and where it
  leads, which rewrites an explorer link `#node=<old address>` before the
  explorer starts.

Render writes the same history into the whole-project map:
`dependencies/map/data/search.json` has
`"moved": {"folders": {<old folder>: <folder>}, "pages": {<old page>: <page>}}`,
every old folder and statement address with the published folder or page it
leads to now, a page left out when the nearest moved folder above it already
leads there. The map opens an old `#part=` or `#result=` link where it went, or
else at the nearest part above it that it knows. Render reads the ledger, its
receipt and the history through `autoform/autoform_cli/moved.py`; it and the
hook hold two copies of the same definitions, which a test keeps identical,
since the site build loads the hook without the engine. Without a ledger the
key is absent; when the receipt or the history cannot be read, render keeps no
moved address in the map and warns, and never fails for it.

Notices are bare redirect pages, as `website/hooks/trim_pages.py` publishes
render's own.
