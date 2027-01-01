# The graph's data

Each result in the ATLAS graph has a page that states it in words, and an *annotation*: a
JSON row that links the page to Lean. Separate small files say which folder a Lean module's
pages go in and describe each work cited. Editors write all of these; the tools write what
they derive from the Lean. This guide says [which file to edit](#the-data-files) for each
change, [what to leave to the tools](#what-the-tools-own) and
[how to render the graph](#rendering-the-graph) for the website.

## Source ownership

- `graph/roadmap/`: pages and reading order; `graph/links/`: annotations (`id`,
  Lean links, navigation, [cards](cards.md#cards)), each in a file of its own
  ([The data files](#the-data-files)).
- `graph/taxonomy.json`, `graph/taxonomy/`, `graph/atlas.json`: placement;
  `graph/references/`: the bibliography docstrings cite;
  `scripts/mathgraph-map.jsonl`: [import map](maintaining.md#the-map); move
  ledger: [retired addresses](cards.md#move-ledger).
- Lean: kinds, status and dependencies
  (`scripts/graph/extract_v2_lean_dependencies.py`; which declarations add
  which dependencies:
  [Statement and proof prerequisites](pages.md#statement-and-proof-prerequisites)).
- `autoform/`: autoform's
  [blueprint format](../../autoform/autoform_cli/reference/blueprint-format.md),
  which these guides extend only where ATLAS needs it; add missing format
  features in `autoform/`.

## What the tools own

Never edit by hand:

- Linked pages' `## Depends on` and `## Proof depends on`, and build-time row
  fields (`kind`, `status`, resolved Lean links, unlinking gone declarations),
  written by `sync_wiki.py lean-facts`
  ([Mathlib-credited pages](maintaining.md#mathlib-credited-pages)). Never commit a row's
  top-level `kind` or `status` (`declarations` and tests fail). The `kind` you do write
  sits inside `extensions`: a [planned statement's](pages.md#writing-pages), or a
  [card's](cards.md#a-card-is-a-folder) in its `card` record.
- Build outputs (never commit): website, `lean-facts` output, `site-src/`,
  `site/`, dependency dump.
- `graph/atlas.json` ([declarations sync](maintaining.md#the-declarations-sync))
  and `scripts/mathgraph-map.jsonl` ([The map](maintaining.md#the-map)).

Run `lean-facts` only in a disposable checkout or worktree whose `graph/`
matches HEAD (`git restore --source=HEAD --staged --worktree -- graph` resets
it).

Every annotation needs a unique, permanent `id` (`af_` and 24 hex digits),
which names its file and, by its first two digits, its folder.
`sync_wiki.py declarations` assigns one to each row it writes, and
`python3 scripts/graph/fragments.py new links PAGE` to a row you add by hand.

## The data files

Each row, placement and bibliography entry is a separate file, so two pull requests
conflict only when they change the same one. The regions, subjects and fields share
`graph/taxonomy.json`. Run the `fragments.py` commands below from the repository root, as
`python3 -I scripts/graph/fragments.py …`:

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

Merges that touch these files have checks of their own:
[Merges](maintaining.md#merges).

## Rendering the graph

`autoform render` writes the data that the website shows: the map, in `dependencies/map/data/`,
and the dependency catalog, `dependencies/index.json`
([what each holds](../../autoform/autoform_cli/reference/site.md#files-render-writes)). To
make them at a commit X, use a dedicated checkout of X, because `lean-facts` rewrites pages and
annotations ([What the tools own](#what-the-tools-own)). You need Python 3.11 to 3.14, uv and
the toolchain in `lean-toolchain`. In Bash:

```sh
(
set -euo pipefail
uv venv .venv
. .venv/bin/activate
uv sync --locked --project autoform --active
lake exe cache get
lake build MathlibExt.Combinatorics.Enumerative.Nontrivial1234_3412Classes
lake build MathlibExt.Combinatorics.Words.TernaryAbelianCubeFreeLowerBound
lake build MathlibExt CSLibExt PhyslibExt Domains WantedExt

scripts/checks/list_v2_modules.sh v2-modules.txt
python scripts/graph/sync_wiki.py mathlib-names build/mathlib-names.txt
lake env lean --run scripts/graph/dump_v2_dependencies.lean v2-modules.txt \
  build/mathlib-names.txt > v2-dependencies.jsonl
python scripts/graph/extract_v2_lean_dependencies.py \
  v2-dependencies.jsonl build/lean-dependencies.json \
  --registry build/mathlib-registry.json --names build/mathlib-names.txt
python scripts/graph/sync_wiki.py lean-facts build/lean-dependencies.json \
  --registry build/mathlib-registry.json
autoform check graph --lean-root .
python scripts/graph/cards.py moves build/card-moves.json
autoform render graph --output site-src --lean-root . \
  --require-declarations --ileans .lake/build/lib/lean
)
```

The data is then in `site-src/`. `cards.py moves` checks the move ledger and writes the receipt
without which render keeps no moved address in the map ([Move ledger](cards.md#move-ledger)).

## Counterparts

A planned statement page (one whose annotation links no Lean declaration) may record its
*counterparts*: the Mathlib or ATLAS declarations that state its result or a close form.
**A counterpart is not a prerequisite.** Write counterparts under
`extensions["org.atlas-wiki"]["counterpart"]` of the page's own row, never in the links
folder's defaults or a card record, as a list of one or more records:

```json
"counterpart": [{"mathlib": "<Mathlib name>", "relation": "weaker",
                 "needs": [{"mathlib": "<Mathlib name>"}, {"atlas": "<ATLAS name>"}]}]
```

- Exactly one of `mathlib` or `atlas`: full Lean name without `_root_.`.
- `relation`: `same` (states page), `stronger` (implies it), `weaker` (implied
  by it) or `variant` (related, neither).
- `needs` (optional): other `{"mathlib": name}` / `{"atlas": name}`
  declarations combining with it to give the page's statement.

No extra keys, no duplicate declaration in a list, and no self-reference in
`needs`. Verify clause by clause against pinned Mathlib or project Lean before
writing. Counterparts are data only (no credit, edges, readiness, status or
derived data; `needs` are not prerequisites). `scripts/graph/cards.py check`
verifies form and place; review checks existence and claim.
