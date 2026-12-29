# Placing pages and cards

**Readers find a result by where it sits.** This guide shows how to choose a folder for a
result's page in the ATLAS graph, gather the pages of one idea into a *card*, and move or
replace a page without breaking its old address.

## Placing pages

- **Follow the taxonomy** (`graph/taxonomy.json`, `graph/taxonomy/`): subject,
  field, any depth of subfields, then topic folders (cards may group pages
  inside a topic: [Cards](#cards)). Subjects with fields hold only field
  folders; unplaced modules sit in `not-yet-classified/` ("Unsorted yet").
- **List each page and subfolder on its parent folder's `README.md`.**
  Unlisted planned pages and subfolders do not appear in site navigation.
- **One annotation per page,** a JSON row in `graph/links/<id[3:5]>/<id>.json` that
  credits at most one Lean declaration; folder rows carry sibling navigation.
- For a module or folder move, follow [Moving a page](#moving-a-page).
  A Lean PR moving declarations to a new module leaves placement
  to the next [graph-sync batch](maintaining.md#graph-sync-batches).

## Library navigation

`graph/coverage/README.md` ends with a hand-written `## Library navigation`
section (for `Domains`, `CSLibExt` and `PhyslibExt`, linked from the root's
"Lean libraries"). Classify entries by source module and distinguish planned
from implemented destinations. Keep that exact H2, its three H3 library
headings and no other H2 (else regeneration refuses), and never edit the
generated counts.

## Moving a page

Use `autoform move`. It keeps the page's `id` and rewrites the links to it, including the
one in its annotation, whose file stays put. In the same PR:

- record each move in the [move ledger](#move-ledger);
- move the page's listing to its new folder's `README.md`;
- if a module or folder changes place, update its placement in `graph/taxonomy/` (a move
  into a card in the same topic changes none);
- if you move, rename or delete a folder, update any placement whose `"folder"` key names it.

To regroup an overfull folder, first merge the tool's `--base` (`origin/main` by default),
then use `scripts/graph/regroup_folder.py` (`--help` / docstring for modes; run once per PR
or pass `--fragment`). Grouping and folder titles remain your choice.

## Cards

<a id="cards-the-graphs-reading-level"></a>A **card** groups statement pages into a reader-facing unit—a **concept card**
(definition with basic facts) or a **result card** (theorem with serving
lemmas)—without replacing them: statement pages keep their annotations,
readiness, tasks and status, and card edges derive from statement edges
(`scripts/graph/cards.py`).

Here, a *statement page* (*leaf*) is any non-folder page under `graph/roadmap/`;
it is *credited* if its annotation credits an ATLAS or Mathlib declaration, and
*page-only* (planned) otherwise. <a id="counterparts"></a>A page-only statement
page may record [counterparts](data.md#counterparts) in its own row.

### A card is a folder

A card is a folder whose `README.md` annotation carries
`extensions["org.atlas-wiki"]["card"]`. Convert an existing single-idea topic
or module folder in place (nothing moves), or gather its pages into a new
subfolder as [Moving a page](#moving-a-page) says (mint missing `id`s first).

```json
{"subject": [{"type": "generic", "uri": "../../roadmap/MeasureTheory/<field>/<topic>/<card>/README.md"}],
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
| row `id` | yes | The card's identity ([What the tools own](data.md#what-the-tools-own)). A folder that becomes a card keeps its id; a missing one is minted fresh. |
| `kind` | yes | `concept` or `result`. |
| `main_article_id` | yes | The `id` of the card's main statement. |
| `importance` | yes | `landmark`, `key` or `supporting`, as reviewed. |
| `level` | yes | `undergraduate`, `graduate` or `research`; for filtering only. |
| `supports` | no | Ids of statement pages outside the folder that the card presents, such as shared lemmas. Shown, never counted. |
| `seeds` | no | Provenance of an imported outline record: exactly `source`, `node` and `revision`, a full commit. |

A card record belongs only on a folder-page row. The row credits no declaration: outside
the `card` record it has no `object`, `kind`, `status` or held marker, and no `org.autoform`
keys other than `navigation` and `area`. The folder page has no frontmatter and uses plain
Markdown with no raw HTML (Autoform publishes HTML as typed text):

- `# Title`: concept or result name.
- Opening (before first `##`): main statement or definition in words, with
  every meaning-changing hypothesis ([Writing pages](pages.md#writing-pages)).
- `## Idea`: brief learner explanation (significance, intuition, proof idea or
  example).
- `## Statements`: each statement page in the folder exactly once, main first, one top-level item each
  opening `- [title](page.md)` with a visible title (optional trailing note
  explaining why it is there).
- `## Background` (optional): teaching links to prerequisite cards (never count
  for readiness, status or derived edges). Elsewhere, link another card only to
  its main statement.
- `## In Mathlib` (optional): unpaged Mathlib facts linked to source line at
  the pinned Mathlib, titled with the declaration name:
  `[text](https://github.com/leanprover-community/mathlib4/blob/<pin>/<Module/Path>.lean#L<line> "<name>")`
  (check verifies form/pin; review verifies the line).
- `## Sources` (optional): literature at checked precision.
- Never `## Depends on`, `## Proof depends on` or `## Informally uses` (edges
  derive from statements; proof citations belong on the statement page).

### Identity and membership

- Identity is the row `id`, whatever its path; never reuse an `id`.
- The main statement is a statement page in the folder with an `id`. It heads
  no other card: a definition heads a concept card, a theorem a result card.
  A Mathlib main heads a result card exactly when its type is a proposition;
  editors classify a page-only main with no kind. Equivalent main changes keep `id`; different mathematics makes a new
  card and retires the old.
- Splits keep `id` on the part keeping the main statement; merges keep the
  surviving main's card `id`. Record retired ids and replacements in the
  [move ledger](#move-ledger).
- A card holds only 1 to 24 statement pages (Autoform's `overfull-container`
  limit), sits at or inside a topic folder (never a subject, field, subfield of
  `graph/taxonomy.json` or generated `part-NN`), and never nests.
- A statement page belongs to its folder's card, or is *unassigned* if the
  folder is not a card. `supports` is separate and many-to-many: no page
  supports its own card.
- The declarations sync puts a new page in the card's parent folder, listed
  as unassigned, never inside or below the card. No new page may take a
  folder name or an address in the move ledger.

### Derived data and checks

`scripts/graph/cards.py rollup` writes uncommitted `build/cards.json`: card
`uses`/`needs` from statement dependencies and the
[Mathlib registry](maintaining.md#mathlib-credited-pages), status from the main
statement's first matching marker (`stale`, `held`, `not ready`, `page only`,
then Autoform's) plus progress, and unassigned pages (see `cards.py` docstring).

`python scripts/graph/cards.py check` must pass. It fails on breaches above and warns on
non-card or cyclic `## Background` links and card targets in
`## Informally uses`. Required `check the graph` runs
`scripts/graph/card_moves.py check`; non-gating `check the cards` runs the
strict check (dependencies equal Lean extraction) and `rollup`.

## Move ledger

The move ledger records every change that retires an address, so that the website can send
readers on to its replacement: one JSON object a line, never rewritten. Paths are Autoform
ids, below `roadmap/` and without `.md`:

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

A folder row moves the folder alone: every moved page and subfolder needs its
own row. Ordinary page or annotation edits need none. Every move since the base
(folder children included) and every card stopping being a card (removed or
declassified; a declassified folder may keep its `id`) needs a row. Exception:
an emptied plain folder's `README.md` (no page left below it) may go without a
row when removed, nothing else holds its address and the site keeps a route
(the check warns where it leads).

Two parts, no symbolic links:

- `scripts/card-moves.jsonl` (frozen): never edit.
- `scripts/card-moves.d/`: one regular file per change,
  `<YYYYMMDDTHHMMSSZ>-<slug>.jsonl` (UTC stamp; lowercase letters, digits,
  hyphens) with at least one row. Never edit, delete or rename a published
  fragment.

Logical order is the frozen file then fragments in byte-sorted name order
(`python scripts/graph/card_moves.py <revision>` prints it). Start fragments
with `python scripts/graph/card_moves.py new-moves <slug>` (`--take-appended`
extracts rows appended to the frozen file) and write rows in order.

Every row must follow the rows it builds on (prior move-in, freeing retirement,
or retirement whose replacements lead to a move-out). Fragments without a
vouched order must be independent: neither may write anything the other
reads or writes. On interacting fragments:

- new fragment sorting before an interacting base fragment:
  `python scripts/graph/card_moves.py new-moves --restamp <file>`;
- two interacting new fragments: combine rows in order into one fragment, or
  land one first and re-check the other on top.

`python scripts/graph/card_moves.py check` checks the rows: one owner per
address, one entry into an address per entry, no cycles. A retired address's
final replacement may live there and move away once, by a later row. With
`--base <commit>` it also checks that the published ledger is unchanged,
new stamps are at most an hour ahead of the check's clock, and the new
fragments satisfy the ordering rules.

`python scripts/graph/cards.py moves OUTPUT.json` checks the ledger against the live
annotations and roadmap and writes the website's move receipt. A chain of moves must end at
an entry with its starting `id`; a retirement names another in `replaced_by`. The strict
check also replays changes since the base and fails on a missing entry with no move or
retirement row.
