# The website

## Local environment and tests

Use Python 3.11–3.14 and the Lean toolchain in `lean-toolchain`.

```sh
uv venv .venv
. .venv/bin/activate
uv sync --locked --project autoform --active
uv pip install -r scripts/requirements-blueprint.txt jsonschema==4.26.0
python -m unittest \
  scripts.graph.test_generate_wiki_navigation \
  scripts.graph.test_generate_wiki_docstrings \
  scripts.graph.test_sync_wiki \
  scripts.graph.test_graph_batch \
  scripts.graph.test_check_mathgraph_map \
  scripts.graph.test_extract_v2_lean_dependencies \
  scripts.website.test_extract_mathlib_graph \
  scripts.website.test_check_blueprint_site_navigation \
  scripts.website.test_site_chrome \
  scripts.website.test_blueprint_workflow \
  scripts.graph.test_blueprint_taxonomy \
  scripts.website.test_card_pages \
  scripts.graph.test_cards \
  scripts.graph.test_check_pages \
  scripts.graph.test_regroup_folder
```

Render from a dedicated checkout. Install the Python environment above in it,
then, in Bash:

```sh
(
set -euo pipefail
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
python scripts/graph/cards.py rollup build/cards.json \
  --dependencies build/lean-dependencies.json \
  --registry build/mathlib-registry.json
autoform render graph --output site-src --lean-root . \
  --require-declarations --ileans .lake/build/lib/lean
mkdocs build --strict --config-file website/mkdocs.yml
python scripts/website/check_blueprint_site.py site-src site
)
```

`lean-facts` rewrites pages and annotations for rendering
([What the tools own](../graph/rules.md#what-the-tools-own)).

### Checking a pull request's pages

`scripts/graph/check_pages.py` checks what a change does to the pages, annotation
rows, move-ledger fragments and linked Lean declarations it touches, in seconds
to minutes, with no Lean build. It reads both commits from Git's objects, runs
nothing of them, and reports only what the change introduces. It reads rows
with the checkout's annotation reader and renders with the checkout's
`website/mkdocs.yml`, so run it from `main`. It needs the blobs of both
commits: it refuses a partial clone.

On your branch, once your work is committed:

```sh
python3 scripts/graph/check_pages.py --base "$(git merge-base origin/main HEAD)"
```

A reviewer runs it from an up-to-date checkout of `main` over the pull
request's merge commit:

```sh
git fetch https://github.com/facebookresearch/atlas-lean.git "pull/<number>/merge"
python3 scripts/graph/check_pages.py --base FETCH_HEAD^1 --head FETCH_HEAD
```

`--files PATH...` (or `--files -` for paths on standard input) limits it to the
listed paths; `--report FILE` writes the findings as JSON. It exits 1 on an
error and 2 when it cannot run.

Errors are what would break the website's build or stop the next graph-sync
batch. Some of them no required check catches, such as a removed or renamed
declaration that a row still holds back (`held`) or lists among its
`duplicates`. On a "linked page not updated" warning, check that the page still
states what its declaration states; if not, fix it as [Say how a pull request
touches the
graph](../contributing/working.md#say-how-a-pull-request-touches-the-graph)
says.

It does not replace the website's build or `check the graph`: what needs the
compiled Lean stays theirs.

The `graph sync` job also runs it, with the change's own copy of the script,
and keeps its report as `check-pages.json` and `check-pages.txt` in the
`graph-sync` artifact. On a pull request that edits `scripts/graph/check_pages.py` or
a script it imports, a reviewer runs `main`'s copy as above instead.

## Page chrome

Keep the theme's share of each page small, for GitHub Pages' size limit
([The GitHub Pages copy](#the-github-pages-copy)). Readers with JavaScript browse with the explorer, which hides Material's
header, sidebars and footer; the theme's layout serves readers without
JavaScript.

- `website/theme/partials/nav.html`: the sidebar. In a folder of more than 50
  entries it lists only the 50 around the page, then a link to the folder page.
- `website/hooks/trim_pages.py`: publishes notices for moved explorer URLs as
  bare redirects and collapses the theme's indentation.
- `website/hooks/title_only_search.py`: one title record per page in the
  search index.
- `website/hooks/card_pages.py`, with
  `website/theme/stylesheets/atlas-cards.css`: shows each card on its folder
  page and keeps every address the card move ledger retired leading to its page
  ([Reading](../graph/cards.md#reading)).

## GitHub Actions and publication

`Blueprint Pages` (`blueprint-pages.yml`) builds the website from `main` at
03:17, 09:17, 15:17 and 21:17 UTC, and on manual runs (**Actions → Blueprint
Pages → Run workflow**).

On a pull request, its first job, `decide whether to build`, runs the build
only if the merge commit changes, against its first parent, a path the job
lists in `BUILD_PATHS`: what builds and checks the website, AutoformBot's
package in `autoform/`, the toolchain pins, the graph and the ledgers its checks
compare with the base. Otherwise only
`test the site scripts` runs, in a few minutes instead of about 50;
`scripts/ci_scope.py` says when even those tests are skipped. Merge groups do
not run the workflow.

What fails where:

- Only a pull request's build checks moves and card retirements since its base
  against the move ledger, and fails on a Mathlib source link that disagrees
  with its title. `main`'s runs only report such a link
  ([mathlib-pages.md](../graph/mathlib-pages.md)).
- `lean-facts` turns a renamed or deleted declaration into an unlinked page,
  not a failure.
- CI's `check the graph` checks the graph as committed and the move ledger's
  integrity ([Move ledger](../graph/cards.md#move-ledger)); `Graph sync`
  checks every pull request's declarations.
- `main`'s scheduled build checks the whole graph, its website and its cards.
  A failure there is fixed on `main`.

With write access, build a branch before it merges with
`gh workflow run blueprint-pages.yml --ref <branch>`, or pick the branch under
**Run workflow**. It builds as `main` does, with no base commit, and skips
publication.

Do not make `build the wiki` a required check: merge groups never report it,
so it would hold every merge group until the queue's timeout.

The jobs:

- `build the wiki`: tests, Lean build, dependency extraction, rendering and
  strict site checks, in one read-only job. It restores the `lake-build-*` and
  `lake-deps-*` builds CI saves from `main` and saves none of its own. It must
  succeed before deployment.
- `build the Mathlib layer`, `build the Mathlib pages` and `check the cards`
  ([Checks and CI](../graph/cards.md#checks-and-ci)) run beside it.
  Deployment waits for none of them.
- Deployment publishes the `build the wiki` job's website. Then, if the
  Mathlib pages job succeeded, `publish the full site` publishes its full
  website. Both are packed for GitHub Pages
  ([The GitHub Pages copy](#the-github-pages-copy)), and `scripts/website/pages_size.sh`
  refuses an archive over 950 MB.
- Only the two deployment jobs can write, and they run no Lean or Python
  package code. Each publishes only if the commit GitHub Pages serves is the
  run's commit or an ancestor of it, so a re-run never takes the website back.
  Runs from before that guard have none: do not re-run their deployment.

`Graph sync` (`graph-sync.yml`) runs on every pull request and merge group. Its
`graph sync` job installs AutoformBot from the commit's `autoform/` and runs the scoped
check of [Maintaining the graph](../graph/maintaining.md) on the merge commit
against its first parent (or the queue's base). It reads Lean sources only,
takes a few minutes, and only reports, in the job summary and the `graph-sync`
artifact.

Publication stays off until a repository maintainer:

1. selects **GitHub Actions** as the Pages source;
2. lets the `github-pages` environment deploy only from `main`, with any
   approvals wanted;
3. sets the Actions variable `BLUEPRINT_PAGES` to `true`;
4. allows the SHA-pinned actions.

Only successful `main` builds publish. Every successful build keeps its website
for a day as the `blueprint-site` artifact, which `build the Mathlib pages`
reads. Successful `main` builds also keep the full website, with its Mathlib
pages, unpacked for three days as `blueprint-site-full`, for hosting elsewhere.

### The GitHub Pages copy

GitHub Pages publishes at most 1 GB, and serves a stored `.gz` file without
`Content-Encoding`, so the browser does not inflate it. The copy uploaded to
GitHub Pages therefore stores each page under `mathlib/`, `roadmap/` and `wiki/`
gzipped, in one bundle per folder (`packed-N.bin`), and leaves a small page at
each address.
That page loads `javascripts/pages-packing.js` (`scripts/website/pages_packing.js`),
which fetches the page's gzip member, checks it, inflates it and opens it in
place. The map's and the explorer's data, the catalog
`dependencies/index.json` and `publication.json` are stored as `.gz` files too
(`publication.json` is published at `publication.json.gz`). `tasks.json`, the
map's `index.json` and every other file are published as built.
`scripts/website/pack_pages_site.py` describes the format.

```sh
python scripts/website/pack_pages_site.py pack site-full site-pages
python scripts/website/pack_pages_site.py check site-full site-pages
```

`pack` writes the copy; `check` requires every file of the website but the
redirect pages below to come back from it byte for byte, and the copy to hold
nothing else. `build the wiki` packs and checks its website before uploading
it, and `build the Mathlib pages` does the same with the full website, on pull
requests too.

The copy leaves out the book's redirect pages. The book publishes under
`wiki/`, and at the old address under `roadmap/` of each of its pages render
writes a page that redirects to it, one for every page of the book. GitHub
Pages serves the site's 404 page at those addresses instead, and that page
sends the address on to the same page under `wiki/`, with its query and
fragment (`website/theme/404.html`), when JavaScript runs. `roadmap/` keeps
the card hook's notices at retired addresses.

Pages load the script as `pages-packing.js?v=4`: bump that version whenever
the small page's format, or the files the script answers with, change.

On GitHub Pages, these pages and the map need JavaScript and
`DecompressionStream`. Without them a page shows the small page's note that it
is stored compressed. The `blueprint-site-full` artifact keeps the full website
as built, with the theme's layout for readers without JavaScript.
