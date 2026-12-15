# Cards: the graph's reading level

A statement page states one precise result, usually one Lean declaration.
Readers navigate by larger units. A **card** is such a unit: a **concept card**
(a definition with its basic facts) or a **result card** (a theorem with the
lemmas that serve it). Cards group statement pages and never replace them: the
statement pages keep their annotations, readiness, tasks and status, and every
edge between cards is derived from the edges between their statements.
`scripts/graph/cards.py` checks the cards and derives their data; its docstring
gives the internals.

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
  Anywhere else, a link to another card's page goes only to its main statement.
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
  card. Its kind fits the card: a definition for a concept card, a theorem for a
  result card (a Mathlib main fits by whether its type is a proposition; its
  editors classify a page-only main with no kind). Moving the card to an
  equivalent main statement keeps its id; a main statement with different
  mathematics makes a new card and retires the old one.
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

`scripts/graph/cards.py rollup` writes `build/cards.json`, a build output that
is never committed. For each card it gives the cards it uses (a statement of one
depends on a statement of the other; cycles show as clusters) and the cards it
needs (its main statement reaches theirs through statements that are no card's
main statement; never cyclic), each with its witnesses, and its status: the
first state that applies to its main statement (`stale`, `held`, `not ready`,
`page only`, then Autoform's), with the progress of its other statements. It
also lists the statement pages no card holds. Dependencies that reach
Mathlib-credited pages come from the build's Mathlib registry
([Mathlib-credited pages](maintaining.md#mathlib-credited-pages)).

## Checks and CI

`python scripts/graph/cards.py check` fails on any breach of the rules above and
names it. It warns about a `## Background` link to a page that is no card's, a
circle of `## Background` links, and an `## Informally uses` link to a card.
The required `check the graph` job checks the move ledger with
`scripts/graph/card_moves.py check`. The graph build runs the strict check (the
cards' dependencies must equal the Lean extraction's) and `rollup` in its
`check the cards` job, which does not gate a merge.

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
the stamp bound and the independence of the new fragments. It needs no package
and writes nothing. `python scripts/graph/cards.py moves OUTPUT.json` also
checks each chain against the annotations and the roadmap as checked out, and
writes the receipt the graph build keeps the moved addresses with. The strict
check also replays every change since the base and fails on an entry of the base
that is gone with no row moving or retiring it.

## Reading

The graph build (`website/hooks/card_pages.py`) shows each card on its folder
page, with its kind, importance, level, status, supports and derived edges, and
keeps every address the move ledger retired leading to its page. Render writes
the same history into the map data that the website reads
(`autoform/autoform_cli/moved.py`). When the rollup fails, no card is shown but
every moved address is kept; when the moved addresses cannot be kept, the
build fails and nothing is published. The hook's docstring gives the routes it
writes and the checks on the receipt and the rollup.
