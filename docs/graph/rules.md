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
  Lean links, navigation, [cards](cards.md)), each in a file of its own
  ([The data files](#the-data-files)).
- `graph/taxonomy.json`, `graph/taxonomy/`, `graph/atlas.json`: placement;
  `graph/references/`: the bibliography docstrings cite;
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

- **Follow the taxonomy** (`graph/taxonomy.json`, `graph/taxonomy/`): subject,
  field, any depth of subfields, then topic folders (cards may group pages
  inside a topic: [Cards](cards.md)). Subjects with fields hold only field
  folders; unplaced modules sit in `not-yet-classified/` ("Unsorted yet").
- **List each page and subfolder on its parent folder's `README.md`.**
  Unlisted planned pages and subfolders do not appear in site navigation.
- **One annotation per page,** its row, in `graph/links/<id[3:5]>/<id>.json`,
  naming at most one Lean declaration; folder rows carry sibling navigation.
  `autoform links set` does not write these files.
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
  rows never carry `kind` or `status` (`declarations` and tests fail).
- Build outputs (never commit): website, `lean-facts` output, `site-src/`,
  `site/`, dependency dump.
- `graph/atlas.json` ([declarations sync](maintaining.md#the-declarations-sync))
  and `scripts/mathgraph-map.jsonl` ([The map](maintaining.md#the-map)).

Run `lean-facts` only in a disposable checkout or worktree whose `graph/`
matches HEAD (`git restore --source=HEAD --staged --worktree -- graph` resets
it).

Every annotation needs a unique, permanent `id` (`af_` and 24 hex digits),
which names its file. `sync_wiki.py declarations` assigns one to each row it
writes, and `python3 scripts/graph/fragments.py new links PAGE` to a row you add
by hand.

### The data files

The rows, the taxonomy and the bibliography are files of one entity each, so
that two pull requests conflict only when they change the same entity:

| Data | File | Add | Change | Remove |
|---|---|---|---|---|
| A page's row | `graph/links/<id[3:5]>/<id>.json` | `fragments.py new links PAGE` | edit the file | delete it, with its retirement in the move ledger |
| A module's placement | `graph/taxonomy/<module>.json` | `fragments.py new taxonomy MODULE --to FIELD --title TOPIC` | edit the file | delete it |
| The taxonomy's regions, subjects, fields and exclusions | `graph/taxonomy.json` | | edit the file | |
| A bibliography entry | `graph/references/<key>.bib` | `fragments.py new bib FILE` | edit the file | delete it |

A row's references are relative to its own folder: its page is
`../../roadmap/<path>.md`. Each row or placement file is one line of JSON in
the form `fragments.py` writes, and `python3 -I scripts/graph/fragments.py check`
(a required check) refuses any other: `check --fix` rewrites a hand-edited
file in that form. `fragments.py export --out DIR` writes the combined files,
one per subject, the taxonomy and the bibliography, for readers that want
them.

A placement's file names its module in a `module` member, which is mandatory
and must be the module its path names. Without it, two modules placed in one
spot would have identical files, and git's rename detection, which pairs a
deleted file with an identical added one, could carry a branch's edit of one
module's placement onto the other's. `MathlibExt/GameTheory/BoutonNim` and
`MathlibExt/GameTheory/NimSumLastPile`, both in the topic Nim, would each have
this file:

```json
{"title": "Nim", "to": "GameTheory/combinatorial-games"}
```

With the member, `graph/taxonomy/MathlibExt/GameTheory/BoutonNim.json` and
`graph/taxonomy/MathlibExt/GameTheory/NimSumLastPile.json` share no line:

```json
{"module": "MathlibExt/GameTheory/BoutonNim", "title": "Nim", "to": "GameTheory/combinatorial-games"}
{"module": "MathlibExt/GameTheory/NimSumLastPile", "title": "Nim", "to": "GameTheory/combinatorial-games"}
```

`fragments.py`'s `split`, `convert`, `export` and `new`, like `check --fix`,
change files on disk (`export` in the folder `--out` names) and never git's
index: `git add` stages what they wrote. `check` without `--fix` changes
nothing.

### Merges

`python3 -I scripts/graph/fragments.py check --base BASE` also checks each
merge commit since `BASE` on its own, so that a commit after a bad merge does
not hide it. The required `check the graph` job runs it against a merge
group's base commit, the commit a push moved `main` from, or a manual run's
first parent.

- A merge of two branches in [the data files](#the-data-files) takes each
  file from one of its parents. Git's rename detection, which pairs a deleted
  file with a similar added one, could otherwise carry a change of one entity
  onto another's file. A change the merge commit makes itself belongs in a
  commit of its own.
- A merge of a branch made before the cutover, and the cutover's own, holds
  exactly what `fragments.py convert` writes: the branch's change since the
  merge base, in the data files, and no combined file. So when the branch
  changed any data, a merge that git committed without `convert` is refused,
  even one that git made without a conflict
  ([A pull request from before the cutover](#a-pull-request-from-before-the-cutover)).
  Run `convert` in a checkout of the merge, `git add -A`, and amend the merge
  with `git commit --amend`. Where `main` changed an entity that the branch
  changed too, no merge passes: undo the branch's change of it before the
  merge, and make it again after.
- An octopus merge, and a merge of a branch made before the cutover whose two
  sides have more than one merge base, cannot be checked and are refused.
- In a shallow or partial clone that lacks the history or an object the check
  reads, it stops with exit 2 and says what to fetch;
  `check --base BASE --missing` lists the objects it lacks. For a merge of a
  branch made before the cutover it lists some of `main`'s data files only
  once that branch's combined files are fetched: fetch what it lists until it
  lists nothing.

## Procedures

### Moving a page

Use `autoform move` (rewrites links, its row's included: the row stays in its
file). In the same PR: update the module's or folder's placement
(`graph/taxonomy/`) if it changes (moves into a card inside the topic go in the
[move ledger](cards.md#move-ledger) instead), list the page on its new folder's
`README.md`, and update any placement's `"folder"` key if moving, renaming or
deleting that folder.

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
   or place the new module (`graph/taxonomy/<module>.json`) in the same PR.

### Bringing in a source

Split large sources by independent sections across agents under one owner for
coverage and dependency consistency. For an imported page, follow
[mathgraph imports](maintaining.md#pages-imported-from-mathgraph). Never
delete or reverse a real dependency to break a cycle.

<!-- retired-paths:begin -->

### A pull request from before the cutover

The cutover is the commit that split the combined files,
`graph/links/<Subject>.jsonl`, `scripts/taxonomy.json` and
`docs/references.bib`, into [the data files](#the-data-files). A branch made
before it still changes the combined files, which `main` no longer has. Bring
it up to date from its checkout:

1. `git merge --no-commit origin/main`. The merge stays open even when git
   merges cleanly, as it does when the branch deleted a whole combined file:
   git sees that deletion and the cutover's as one change.
2. `python3 -I scripts/graph/fragments.py convert --base "$(git merge-base HEAD MERGE_HEAD)"`
   writes into the data files each row, placement and bibliography entry, and
   the taxonomy's core, that the branch changed since the merge base, and
   deletes the combined files the merge left. It finds the branch's side from
   the merge itself, and replays the deletion of a whole combined file even
   when git merged it cleanly. A change of a value's JSON type, `true` to
   `1` say, is a change. Where `main` changed an entity that the branch
   changed too, or has a placement or entry whose name differs from one of
   the branch's only in case, it writes nothing and names each such
   conflict. Git's rename detection can pair a combined file with a data file
   that reads alike and carry the branch's edit onto it: `convert` puts such
   a file back as `main` has it.
3. `git add -A` stages what `convert` wrote and deleted, which resolves the
   merge's conflicts on the combined files.
4. `python3 -I scripts/graph/fragments.py check --base origin/main` checks the
   result; `git commit` then ends the merge.

`convert` checks everything before it writes anything. It writes nothing when
the result would not pass `check`, or when a file it would write or delete
holds something git's merge did not put there, such as a note added to a
combined file in conflict, an edit, staged or not, of a data file, or an
executable bit set or cleared on either, staged or not: keep such an edit
elsewhere, put the file back as git left it, mode and all, and run `convert`
again.

<!-- retired-paths:end -->
