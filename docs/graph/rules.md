# Graph rules

The graph covers `MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains` and
`WantedExt`. These rules bind every PR changing
[the graph](../contributing/working.md#lean-pull-requests-and-graph-pull-requests)
([review](../contributing/reviewing.md#wiki-and-graph-prs)). They extend
AutoformBot's
[blueprint format](../../autoform/autoform_cli/reference/blueprint-format.md)
only where ATLAS needs it; add missing format features in `autoform/`. Syncing
and special rows live in [Maintaining the graph](maintaining.md).

## Source ownership

- `graph/roadmap/`: pages and reading order; `graph/links/`: annotations (`id`,
  Lean links, navigation, [cards](cards.md)).
- `scripts/taxonomy.json`, `graph/atlas.json`: placement;
  `scripts/mathgraph-map.jsonl`: [import map](maintaining.md#the-map); move
  ledger: [retired addresses](cards.md#move-ledger).
- Lean: kinds, status and dependencies
  (`scripts/graph/extract_v2_lean_dependencies.py`). Definition values (`def`,
  `abbrev`, `inductive`, data `instance`) add statement dependencies; proofs
  (theorems, proposition `instance`, `opaque` bodies) add proof dependencies
  only.

## Writing pages

These rules bind what a PR writes or changes, including on existing
pages; they do not require a sweep of untouched pages on `main`.

- **State what the declaration states** in standard notation (`$P_i$`, not `P i`)
  for a reader who knows no Lean: introduce every symbol; state every variable,
  hypothesis, typeclass assumption and meaning-changing convention (`x / 0 = 0`,
  truncated subtraction, `[NeZero q]`); unfold project definitions in words;
  note degenerate quantifier cases (zero, empty set, impossible hypotheses);
  keep exact relation/connective strength (`≤` vs `<`, implication vs
  equivalence). Fix the Lean docstring too (same PR or linked issue; sync
  reports drift one way only). For a false, vacuous or mis-specified
  declaration, state the source's mathematics and hold it back
  ([Held declarations](maintaining.md#held-declarations)).
- **Link only a declaration stating the page's main result.** Never move the
  main result into `## Remarks` to fit a link; leave the page planned or unlink
  it. Put extra source claims under `## Remarks`, opening with "The source's
  claims beyond the statement above.": credited paraphrases with locators, plus
  a note (e.g. "The source is an unrefereed preprint.") when unsettled
  ([Sources](../contributing/sources.md)). Link an existing page that states
  a claim instead of restating it. Anything else, including a derivation or
  counterexample, goes in the issue or pull-request body. Synced docstrings
  follow this rule ([Changed declarations](../contributing/working.md#changed-declarations)).
- **Be unambiguous.** A planned page states its result precisely and cites the
  source it follows, against which it is reviewed. For settlement and its
  exceptions, see [What settles a claim](../contributing/sources.md#what-settles-a-claim).
- **Leave no gaps.** Planned pages write `## Depends on` and
  `## Proof depends on` (counted for readiness) and drop them once linked—only
  when the declaration states the result and records its prerequisites
  ([Expanding a node](#expanding-a-node)).
- **Count what is not yet in Lean.** A planned page stating a result sets
  `"extensions": {"org.atlas-wiki": {"kind": "theorem"}}` (or `lemma`, `def`,
  `abbrev`, `instance`, `structure`, `class`, `inductive`, `opaque`;
  `lean-facts` refuses others) and lists every statement prerequisite (planned
  included) under `## Depends on` so it becomes a task when ready and keeps its
  topic unproved. Definition main statements take a definition kind (proved
  results count on their own pages); result main statements take `theorem` or
  `lemma`. Held pages take their declaration's kind (`theorem_wanted` is
  `theorem`, while a result held back as a `def` of a proposition records
  `theorem` or `lemma`). Omit `kind` on expositions and rows naming an ATLAS
  declaration as a reference; if an unlinked ATLAS declaration already states
  the result, relink instead.
- **One page per result.** Search the [wiki](#searching-the-wiki) and pinned
  Mathlib first; link existing pages instead of restating. Let
  `sync_wiki.py declarations` create pages for documented declarations; record
  repeated declarations in [`duplicates`](maintaining.md#duplicates).
- **Write maths the website renders.** Put display `$$…$$` in its own block
  with blank lines around it (indented four spaces in a list item), or it
  renders inline. Where a literal dollar needs escaping, use `&#36;` or
  inline code: Markdown strips the backslash in `\$`. The website check fails
  on unpaired delimiters or `$` attached to TeX-shaped text. Put an inline
  formula wider than its paragraph in a scrolling display, and use
  only supported commands
  ([MathJax](../../autoform/autoform_cli/reference/site.md#mathjax)).
- **Prose is timeless.** Don't describe library state ("not formalized yet");
  dated status lines are fine.
- **`## Informally uses`** lists existing pages (never itself) used by the
  cited proof but not needed in Lean; it closes no cycle and never counts
  toward readiness.

### Searching the wiki

Run `autoform search graph '<words>'` with distinctive statement words, and
again by Lean name if known. Matching is literal AND across title, Lean name,
path, statement and ancestor titles, with no synonyms or prefixes
([search contract](../../autoform/autoform_cli/reference/search.md#search-contract)).
Treat a result as new only if retries with fewer words and the usual alternate
names of its objects find no page stating it. Bound output with `--limit` (never `head`) and narrow truncated queries.
Don't substitute a more general, special-case or similar page; link it where
used.

## Nodes still to expand

Mark a planned page needing breakdown with
`"extensions": {"org.autoform": {"not_ready": true}}` (never a statement or
proof task; keeps its folder unfinished; broken down as a
[graph task](../contributing/picking-work.md#graph-tasks)). State what it
covers, its sources and what a good expansion contains. An
[expansion](#expanding-a-node) replaces it. Mark any new page that is still
high-level as a `not_ready` node.

## Placing pages

- **Follow `scripts/taxonomy.json`:** subject, field, any depth of subfields,
  then topic folders (cards may group pages inside a topic: [Cards](cards.md)).
  Subjects with fields hold only field folders; unplaced modules sit in
  `not-yet-classified/` ("Unsorted yet").
- **List each page and subfolder on its parent folder's `README.md`.**
  Unlisted planned pages and subfolders do not appear in site navigation.
- **One annotation per page** in `graph/links/<Subject>.jsonl` (`roadmap.jsonl`
  for root), naming at most one Lean declaration; folder rows carry sibling
  navigation. `autoform links set` does not write these files.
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

## What the tools own

Never edit by hand:

- Linked pages' `## Depends on` and `## Proof depends on`, and build-time row
  fields (`kind`, `status`, resolved Lean links, unlinking gone declarations),
  written by `sync_wiki.py lean-facts`
  ([Mathlib-credited pages](maintaining.md#mathlib-credited-pages)). Committed
  rows never carry `kind` or `status` (`declarations`, `ids` and tests fail).
- Build outputs (never commit): website, `lean-facts` output, `site-src/`,
  `site/`, dependency dump.
- `graph/atlas.json` ([declarations sync](maintaining.md#the-declarations-sync))
  and `scripts/mathgraph-map.jsonl` ([The map](maintaining.md#the-map)).

Run `lean-facts` only in a disposable checkout or worktree whose `graph/`
matches HEAD (`git restore --source=HEAD --staged --worktree -- graph` resets
it).

Every annotation needs a unique, permanent `id` (`af_` and 24 hex digits),
assigned by `sync_wiki.py declarations` or `sync_wiki.py ids`; missing ids stop
`autoform work`.

## Procedures

### Moving a page

Use `autoform move` (rewrites links). In the same PR: update
`scripts/taxonomy.json` if the module's or folder's placement changes (moves
into a card inside the topic go in the [move ledger](cards.md#move-ledger)
instead), list the page on its new folder's `README.md`, move its annotation
to the new subject's links file if changing subjects, and update any
placement's `"folder"` key if moving, renaming or deleting that folder.

To regroup an overfull folder, first merge the tool's `--base` (`origin/main`
by default), then use
`scripts/graph/regroup_folder.py` (`--help` / docstring for modes; run once per
PR or pass `--fragment`). Grouping and folder titles remain your choice.

### Expanding a node

1. Add new pages beside the node, list them on the folder page, and move the
   node's prose and sources to them or the folder page.
2. Delete the node's page and annotation (never reuse its `id`), add its
   retirement row to the PR's [move-ledger](cards.md#move-ledger) fragment, and
   redirect each link from the retired node to the new pages that link needs
   (`autoform check` fails on links left under `## Depends on` or `## Proof depends on`).
3. Give each new page its prerequisites; record order among new planned pages
   in their `## Depends on`.
4. Keep a low-level page planned until its Lean statement contains every
   statement prerequisite and every proof prerequisite is proved. Only then
   make it a `theorem_wanted` or `def_wanted` in `WantedExt` with a docstring,
   never merely to show it ready. Use a module whose pages the folder holds,
   or place the new module in
   `scripts/taxonomy.json` in the same PR.

### Bringing in a source

Split large sources by independent sections across agents under one owner for
coverage and dependency consistency. For an imported page, follow
[mathgraph imports](maintaining.md#pages-imported-from-mathgraph). Never
delete or reverse a real dependency to break a cycle.
