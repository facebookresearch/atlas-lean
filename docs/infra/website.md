# The website

How the website is built, tested and published. What the graph holds, and the
rules for changing it, are in [Graph rules](../graph/rules.md).

## Local environment and tests

Use Python 3.11–3.14 and the Lean toolchain in `lean-toolchain`.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r scripts/requirements-blueprint.txt \
  "git+https://github.com/facebookresearch/autoform-bot@$(cat .github/autoform-ref)"
python -m unittest \
  scripts.test_generate_wiki_navigation \
  scripts.test_generate_wiki_docstrings \
  scripts.test_sync_wiki \
  scripts.test_graph_batch \
  scripts.test_import_mathgraph \
  scripts.test_extract_v2_lean_dependencies \
  scripts.test_extract_mathlib_graph \
  scripts.test_check_blueprint_site_navigation \
  scripts.test_site_chrome \
  scripts.test_blueprint_workflow \
  scripts.test_blueprint_taxonomy \
  scripts.test_card_pages \
  scripts.test_cards \
  scripts.test_check_pages
```

Render from a dedicated checkout that excludes `v1/`, as the
workflow does. Do not change an existing checkout's sparse settings while it
has uncommitted work. For a fresh clone:

```sh
git clone --filter=blob:none --sparse \
  https://github.com/facebookresearch/atlas-lean.git atlas-blueprint
cd atlas-blueprint
git sparse-checkout set --no-cone '/*' '!/v1/'
```

Install the Python environment above in that checkout, then:

```sh
(
set -euo pipefail
lake exe cache get
lake build MathlibExt.Combinatorics.Enumerative.Nontrivial1234_3412Classes
lake build MathlibExt.Combinatorics.Words.TernaryAbelianCubeFreeLowerBound
lake build MathlibExt CSLibExt PhyslibExt Domains WantedExt

scripts/list_v2_modules.sh v2-modules.txt
python scripts/sync_wiki.py mathlib-names build/mathlib-names.txt
lake env lean --run scripts/dump_v2_dependencies.lean v2-modules.txt \
  build/mathlib-names.txt > v2-dependencies.jsonl
python scripts/extract_v2_lean_dependencies.py \
  v2-dependencies.jsonl build/lean-dependencies.json \
  --registry build/mathlib-registry.json --names build/mathlib-names.txt
python scripts/sync_wiki.py lean-facts build/lean-dependencies.json \
  --registry build/mathlib-registry.json
autoform check blueprint --lean-root .
python scripts/cards.py moves build/card-moves.json
python scripts/cards.py rollup build/cards.json \
  --dependencies build/lean-dependencies.json \
  --registry build/mathlib-registry.json
autoform render blueprint --output site-src --lean-root . \
  --require-declarations --ileans .lake/build/lib/lean
mkdocs build --strict --config-file website/mkdocs.yml
python scripts/check_blueprint_site.py site-src site
)
```

These shell snippets use Bash; the second runs in a subshell that stops at the
first failing command without changing your shell's options. `lean-facts`
updates the local pages and annotations for rendering: run it in a disposable
checkout, never commit those derived changes, and run it again only on a clean
one ([What the tools own](../graph/rules.md#what-the-tools-own)). Because the
rendered website then differs from the commit, `autoform render` leaves out each
page's link to its Markdown source; restoring those links is tracked in
[#4993](https://github.com/facebookresearch/atlas-lean/issues/4993). Missing
compiled modules or import collisions fail the workflow rather than silently
publishing a partial graph. The ordinary repository CI remains the authority for
the libraries' build and trust-policy checks; it also imports the same modules
together (`scripts/check_declaration_collisions.sh`), so a pull request that
adds a colliding declaration fails there.

### Checking a pull request's pages

`scripts/check_pages.py` checks, in seconds to a few minutes, what a change does
to the pages, annotation rows, move-ledger fragments and linked Lean
declarations it touches, without the Lean build or the website that the
`build the wiki` job needs. It reads both commits from Git's objects only and
runs nothing of them, and it reports only what the change introduces: a problem
the base already had is left out. On your branch, once your work is committed
(it reads commits, not the working tree), with the Python environment above:

```sh
python3 scripts/check_pages.py --base "$(git merge-base origin/main HEAD)"
```

A reviewer checks a pull request from an up-to-date checkout of `main`, whose
scripts run, over the pull request's merge commit, whose first parent is the
base it merges into:

```sh
git fetch https://github.com/facebookresearch/atlas-lean.git "pull/<number>/merge"
python3 scripts/check_pages.py --base FETCH_HEAD^1 --head FETCH_HEAD
```

`--files PATH...` (or `--files -`, one path a line on standard input) keeps only
the changed paths listed and the findings about them, for a branch that changes
many pages in one go. `--report FILE` writes the findings as JSON. It prints the
first 100 findings, errors first, then how many pages, rows, ledger rows and
Lean modules it checked and how long it took, and exits 1 on an error and 2 when
it cannot run.

Errors are what the website's build fails on or publishes broken, or what stops
the next graph-sync batch, on the pages and rows the change touches:

- a page Autoform's check of what the website may publish refuses, so the
  website shows it as typed; a page that is a symbolic link, or in a folder that
  is one;
- a math delimiter that does not pair;
- a link on a changed page, as the website renders it, to a file the head lacks,
  through a symbolic link, or to an anchor its target does not have;
- a page left as it was that links to a page the change deletes or moves, or to
  a heading it removes, as a folder page that still lists a deleted page does;
- a `blueprint/links/_defaults.json` that Autoform cannot use, or that sets
  `kind` or `status`;
- a links line that is no JSON object, or no strict JSON (a key given twice,
  `NaN`); a row with `kind` or `status`; an id that is missing, malformed or on
  two rows; a page with no row or with two, or whose id changes; a row of a
  removed page left behind, or about no one page; two rows crediting one
  declaration, or a row holding back a declaration another row credits;
- an article id that disappears without a row of a new move-ledger fragment
  retiring it, as when a plain folder is emptied and its folder page goes with
  no ledger row leaving an address below it;
- the move ledger as `check the graph` checks it, each chain of moves against
  the head's tree, and every change of address or id since the base reconciled
  with the new fragments' rows, as the card check does (`an article keeps its
  id`);
- a Lean declaration the change removes or renames that a row still credits,
  holds back (`held`) or lists among its `duplicates`: no required check
  catches the last two, and they stop every graph-sync batch;
- a changed path with a `..`, `.` or empty part, which no checkout writes.

Warnings:

- a page or folder the change adds that its folder page does not list;
- a new folder whose name is longer than 48 characters or not ASCII, or is its
  title's slug but for `generate_wiki.slugify`'s cut at 48 characters or the
  letters it drops that are not ASCII;
- a card the change touches whose folder breaks the
  [card rules](../graph/cards.md#a-card-is-a-folder) that need no build;
- an emptied folder whose folder page goes while a ledger row leaves an address
  below it: the card check then needs the website to keep a route for it;
- a `_defaults.json` that differs from the checkout's;
- a math span on a changed page that opens or closes on a space;
- a docstring the change adds or edits whose page the next graph-sync batch
  would write with such a span or delimiter;
- "linked page not updated": a page whose declaration's statement or docstring
  the change edits while it leaves the page as it was. Check that the page still
  states what the declaration states; if not, fix it as [Say how a pull request
  touches the
  graph](../contributing/working.md#say-how-a-pull-request-touches-the-graph)
  says. A definition's, a structure's, a class's or an inductive type's
  statement is its value, fields or constructors too, but for the proofs in them
  (a definition's value that a tactic block builds is no proof), and names are
  compared up to their namespaces;
- a page over 250 KB, or with a paragraph longer than 20,000 characters or with
  more than 3,000 links, which it does not read, and such a page left as it was
  that may link to what the change removes.

Run it in a clone that has the blobs of both commits. It never fetches a
missing object: it refuses a partial clone (`git clone --filter=blob:none`)
before reading anything, whatever git's version, and exits 2, saying it needs
such a clone.

It does not replace the website's build: what needs the compiled Lean
(dependencies, `lean-facts`, the strict card check against the extraction,
`autoform check`) and the rendered website as a whole stay that build's and
`check the graph`'s. It reads rows with the checkout's annotation reader and
renders with the checkout's `website/mkdocs.yml`, so run it from `main`.

The advisory `graph sync` job runs it on every pull request and merge group, in
a step after its sync check, against the commit that check compares with: a
pull request's merge commit against its first parent, a merge group against the
queue's base. The step only reports, and cannot fail the job: its findings go to
the job's summary, and its report to the `graph-sync` artifact, as
`check-pages.json` and `check-pages.txt`. It runs the change's own copy of the
check, so on a pull request that edits `scripts/check_pages.py` or a script it
imports, a reviewer runs `main`'s copy over the merge commit, as above, rather
than reading the job's result.

## Page chrome

GitHub Pages publishes a website of at most 1 GB, so the theme's share of each
page is kept small. Readers with JavaScript browse with the explorer, which
hides Material's header, sidebars and footer; the theme's layout serves readers
without JavaScript and the explorer's fallback.
`website/theme/partials/nav.html` lists Home, the sections above the page, the
page's siblings and its own entries; each folder page lists its children too. In
a folder of more than 50 entries, a page's sidebar lists only the 50 entries
around it, then a link to the folder page, which lists them all, so that a
page's sidebar stops growing with its folder. `website/hooks/trim_pages.py`
publishes the renderer's notices for moved explorer URLs as bare redirects and
collapses the theme's indentation, `website/hooks/title_only_search.py` keeps
one title record per page in the search index, and `website/hooks/card_pages.py`
shows each card on its folder page, from card data of the commit being built,
and keeps every address the card move ledger retired leading to its page, with
the ledger check's receipt of that commit and with or without card data
([cards.md](../graph/cards.md#reading)), with
`website/theme/stylesheets/atlas-cards.css`.

## GitHub Actions and publication

`Blueprint Pages` builds the website from `main` at 03:17, 09:17, 15:17 and
21:17 UTC and on manual runs (**Actions → Blueprint Pages → Run workflow**). It
starts on every PR too, but its first job, `decide whether to build`, lets the
build run only when the PR's merge commit changes, compared with its first
parent, what builds and checks the website: the scripts its jobs run and their
tests, `scripts/check_public_references.py`, which the importer imports, the
website configuration (`website/`), the documents the build reads
(`docs/mathgraph-import.md`, whose JSON schemas a test of the importer compares
with the importer's, and `docs/mathlib-layer.md`, which the Mathlib layer job
copies into its artifact), the workflows, which its tests read,
`.github/autoform-ref`, the toolchain pins (`lean-toolchain`,
`lake-manifest.json`, `lakefile.toml`, or a `lakefile.lean`, which Lake would
prefer), or a Python toolchain file uv would read from the root
(`.python-version`, `.python-versions`, `uv.toml`, `pyproject.toml`, or an
environment in `.venv/`); a `.gitattributes` file anywhere counts too, since it
can change how the checkout writes what the build reads, and so does a file
committed where the build writes or fetches its outputs (`build/`, `site/`,
`mathlib-graph/` and the like), and so does a `publication.json` or
`manifest.json` anywhere, in any letter case, file or directory, which can make
Autoform leave its directory out of the Lean source index. It also lets it run
when the PR changes the graph (`blueprint/`, but modules' sidecars), whose
pages, annotations and website inputs it builds and checks, or one of the two
ledgers its checks compare with the PR's base commit, the import map
`scripts/mathgraph-map.jsonl` ([The map](../mathgraph-import.md#the-map)) and
the card move ledger, `scripts/card-moves.jsonl` and the fragments of
`scripts/card-moves.d/` ([Move ledger](../graph/cards.md#move-ledger)). Only a
PR's build checks the graph's moves and card retirements since that base against
the move ledger, and fails on a Mathlib source link that disagrees with its
title: `main`'s runs have no base commit and report such a link without failing
([mathlib-pages.md](../graph/mathlib-pages.md)). The job reads the PR's whole
diff: a `paths` filter would be matched against its first 300 changed files
only, so a PR with more changed files outside the list, Lean files say, could
hide a listed file after them. On any other PR, the build's jobs are skipped and
`test the site scripts` runs the build's unit tests alone, in a few minutes, so
that PRs that change only Lean library files, `scripts/taxonomy.json`,
`scripts/wiki-sync.json` or modules' sidecars (`blueprint/modules/`) do not wait
about 50 minutes for the build, while the tests that read such files still run:
some check the committed taxonomy as the `build the wiki` job, the Mathlib
layer's strict join and the Mathlib pages read it. A PR that changes only Lean
library files those tests do not read, provenance and documentation skips them
too: `scripts/ci_scope.py` lists the four Lean modules and the document the
tests read besides the graph's data and their own code. `lean-facts` turns a
renamed or deleted declaration into an unlinked page rather than a failure, CI's
`check the graph` checks the graph as committed and, on every PR and merge
group, the move ledger's integrity ([Move
ledger](../graph/cards.md#move-ledger)), `Graph sync` checks every PR's
declarations, and `main`'s scheduled build checks the whole graph, its website
and its cards as they stand, a failure there being fixed on `main`. The ledger
step, `scripts/card_moves.py check --base` against the commit the merge commit
or group was made from, is there because fragments, with distinct names, merge
without the shared end-of-file conflict of one file, so that only this step sees
them together before they merge. It reads the ledger's files and Git tree-entry
metadata (names, modes and types) for regular roadmap `README.md` files, not
page contents, and nothing else: it fails on rows that break a rule among them,
an edited frozen file, an edited merged fragment or new fragments that interact.
Whether each move ends at a live page is the `build the wiki` job's ledger
step's (`scripts/cards.py moves`), and whether every move since the base has its
row stays `check the cards`'s; neither gates a merge. A push to main checks the
combined ledger alone. With write access, build and check a branch before it
merges with `gh workflow run blueprint-pages.yml --ref <branch>`, or pick the
branch under **Run workflow**: the run builds the branch as a run of `main`
does, without a base commit, but skips what only publication needs (packing the
`build the wiki` job's website for GitHub Pages, keeping the full website, the
Pages uploads and the deployments, below). Merge groups do not run the workflow
at all: it is not a required check, so a merge-group run could not stop a merge,
and CI's required build already imports every v2 module together
(`scripts/check_declaration_collisions.sh`). Do not make `build the wiki` a
required status check: merge groups never report it, so a required check would
hold every merge group until the queue's timeout removed it. Its unique
`build the wiki` check must succeed before deployment. Tests, Lean compilation,
dependency extraction, rendering, and strict website checks run in one read-only
job from one checkout. The job restores the builds CI saves from `main`, under
CI's keys: the `lake-build-*` build of the commit a PR is tested against, else
`main`'s newest, and the `lake-deps-*` package builds. It saves no cache of its
own. The Mathlib layer is built beside it, from the same builds, in a second
read-only job, `build the Mathlib layer`, the Mathlib pages in a third,
`build the Mathlib pages`, and the card scripts are tested and the cards checked
in a fourth, `check the cards`, from the `build the wiki` job's dependency
artifact ([cards.md](../graph/cards.md#checks-and-ci)); deployment waits for
none of them: it publishes the `build the wiki` job's website, packed for GitHub
Pages like the full website. Once it has, and if the Mathlib pages job
succeeded, `publish the full site` publishes that job's full website, packed for
GitHub Pages ([The GitHub Pages copy](#the-github-pages-copy)). Before either
website is uploaded, `scripts/pages_size.sh` measures it as the upload packs it
and refuses an archive over 950 MB, 5% below 10^9 bytes, since GitHub Pages
publishes sites of up to 1 GB. The `build the wiki` job checks the move ledger
its website serves and derives the card data its website shows itself, after
`lean-facts` and before rendering, in two steps that fail closed: a card error
leaves the website without cards but with its moved addresses, and fails
`check the cards` only; an invalid ledger leaves it without either
([cards.md](../graph/cards.md#reading)). The only write-capable jobs are the two
Pages deployment jobs; they run no Lean or Python package code. Each first reads
the commit of the website GitHub Pages serves, from its newest successful
deployment, and publishes only if it is the run's commit or one of its
ancestors; otherwise, or if that commit cannot be read, the job fails and
publishes nothing. A re-run, after "Re-run failed jobs" say, therefore never
takes the website back to an earlier commit. Runs from before this check have no
such guard: do not re-run their deployment.

`Graph sync` runs on every PR, Lean-only ones included, and on every merge
group. Its `graph sync` job checks out the PR merged into its base, installs
Autoform at `.github/autoform-ref` as the `build the wiki` job does, and runs
the scoped check of [Maintaining the graph](../graph/maintaining.md) against the
merge commit's first parent, or the queue's base on a merge group. It reads the
Lean sources only, with no Lean build, and takes a few minutes. It only reports
for now: the check's step cannot fail the job, which is not a required check.
The verdict, the command that fixes it and whether the PR's graph changes are
only the sync's go to the job summary and the `graph-sync` artifact. A PR that
changes Lean and, of the graph files, only links files and existing pages, and a
merge group, are held only to the check's errors: the links and markers their
Lean leaves behind, which the summary lists alone. With none, the job says that
the next graph-sync batch writes their pages, asks for no sync, and lists the
pages whose declaration's docstring changed, to check.

Publication is disabled until a repository maintainer:

1. Selects **GitHub Actions** as the Pages source.
2. Configures the `github-pages` environment to permit only `main` and any
   desired deployment approvals.
3. Sets repository Actions variable `BLUEPRINT_PAGES` to `true`.
4. Allows the SHA-pinned actions. `build the wiki` stays an optional check,
   for the reason above.

Only successful `main` builds publish. PRs, merge groups, and manual runs on
other branches never upload a Pages artifact or request deployment: the first
job compares the run's ref with `refs/heads/main` exactly, since an
expression's `==` ignores case and would take a branch `Main` for `main`. Every
successful build keeps the built website for a day as the `blueprint-site`
artifact, which `build the Mathlib pages` reads; `main`'s can be downloaded or
mirrored. Successful `main` builds also keep the website with its Mathlib pages
for three days as the `blueprint-site-full` artifact, unpacked, for hosting
elsewhere. No repository setting is changed merely by adding this workflow.

### The GitHub Pages copy

GitHub Pages publishes sites of up to 1 GB. It compresses the files it sends but
counts the files it stores, and it serves a stored `.gz` file as
`application/gzip`, without `Content-Encoding`, so the browser leaves it
compressed. Its copies of the `build the wiki` job's website and of the full
website therefore store each page under `mathlib/` and `roadmap/` gzipped, in a
bundle of its folder, `packed-N.bin`: the folder's pages one gzip member after
another, in the order of their paths, a new bundle starting where the next page
would take one past 1 MiB. The Pages archive gives each file a 512-byte header
and pads it to a whole block, so one bundle a folder saves both on every page.
At the page's address, a small page with the same title names the page's bundle,
where its member starts, its length and its last 8 bytes, the gzip trailer that
holds the page's CRC-32 and length, and loads `javascripts/pages-packing.js`
(`scripts/pages_packing.js`) as `pages-packing.js?v=3`, a version bumped
whenever the small page's format or the files the script answers with change, so
that a new copy never runs an older cached script. The script fetches the
member, asking for its bytes alone by range and cutting it from the whole bundle
when the server sends that, checks that it is a gzip member with that trailer,
inflates it with `DecompressionStream` and opens it in place of the small page,
at the same address and anchor. GitHub Pages lets browsers keep a page for 10
minutes, so after a deploy a cached small page may name a place that the new
bundle gives another page, or a cached bundle may hold another page where a new
small page points: when the member does not check, or cannot be fetched or
inflated, the script fetches the small page once more, past the cache, and the
member it names then, past the cache too, or says why; it never opens another
page. It also opens a small page of a copy made before bundles, which names its
page's own `PAGE.gz` in its folder. The explorer and the project map fetch the
pages they show: the script answers their fetch of a stored page with the
inflated page, which it finds from the small page at the page's address in the
same way, so the other pages that run either, the home page,
`coverage/index.html`, the standalone map `dependencies/map/index.html` and the
pages under `sources/`, load it first in their head, by the same versioned
address. The project map's data under `dependencies/map/data/`, its parts,
`search.json` and `relations.json`, and the explorer's scope and chapter data
under `dependencies/scopes/` and `dependencies/chapters/` are stored gzipped
too, as `FILE.gz` with nothing at their address: only the map and the explorer
fetch them, and the script answers those fetches with the inflated file. In the
copy's catalog, `dependencies/index.json`, each `data_url` that names such a
file names its stored copy, `FILE.gz`, which the script answers the same way,
and `dependencies/wiki-links.json` gives that catalog's SHA-256 as
`index_sha256`, as the explorer requires. The catalog is stored gzipped too, as
`dependencies/index.json.gz`: the script answers the explorer's fetch of
`dependencies/index.json` with it, inflated, so the explorer hashes those bytes,
and the pages' links that download the catalog name
`dependencies/index.json.gz`, which the browser saves gzipped. Its own address
holds only a short note that names `index.json.gz`, so that a reader or a tool
that asks there learns where the catalog is, and an explorer run by an older
copy of the script, which fetches that address itself, finds no catalog and says
so. Where the copy has no `dependencies/index.json.gz`, as a copy made before it
was stored so, the script reads the catalog at its own address instead. The
`blueprint-site` and `blueprint-site-full` artifacts keep the catalog,
`dependencies/wiki-links.json` and the pages as built. Autoform's manifest of
the render, `publication.json`, which nothing in the website reads, is stored
the same way, as `publication.json.gz` with nothing at its address: on GitHub
Pages it is published at `publication.json.gz`, not at `publication.json`, while
the `blueprint-site` and `blueprint-site-full` artifacts keep it plain. The
map's `index.json` and every other file are published as built: the pages that
run the explorer preload the map's `index.json`, and tools outside the website
read `tasks.json`.

```sh
python scripts/pack_pages_site.py pack site-full site-pages
python scripts/pack_pages_site.py check site-full site-pages
```

`pack` writes the GitHub Pages copy. `check` requires every file of the website
to come back from it byte for byte, as its copy, by inflating its stored copy or
its member of its folder's bundle, by removing the script tag `pack` added or by
undoing the changes to `data_url`, to `index_sha256` and to the links to the
catalog above, each small page to be the one `pack` writes and to name its
page's member, with its trailer, where `pack` puts it, each member to be exactly
the one `pack` writes and to inflate to the page, each bundle to hold its
members and nothing else, each stored data file, the catalog and
`publication.json` to have no plain copy and no page to link to, preload or load
it, the catalog's address to hold the note, each `data_url` that names a stored
data file to name its stored copy, and the copy to have no other file. The
`build the wiki` job packs and checks its website before uploading it; the
Mathlib pages job does the same with the full website, on pull requests too. On
the full website of 27 November 2026 (39,342 files, 3,044,837,982 bytes), the
20,215 pages under `mathlib/` and `roadmap/` go from 2,449,502,501 bytes to
297,650,911 bytes with their small pages, and the map's 258 data files from
356,448,636 bytes to 30,076,853 bytes: a copy of 566,619,937 bytes in 59,558
files, whose Pages archive has 635,176,960 bytes, against 961,556,480 bytes with
the pages alone stored gzipped. The `build the wiki` job's website of that day
(28,954 files, 1,705,855,924 bytes) packs into 423,294,011 bytes, a Pages
archive of 472,862,720 bytes.

On GitHub Pages, these pages and the map need JavaScript and a browser with
`DecompressionStream`, which every major browser has had since 2023, to open.
Without them, and for search engines that do not run JavaScript, a page is the
small page, whose note, shown after two seconds, says that it is stored
compressed (the small page usually fits in one 512-byte block of the
archive); the theme's layout for readers without JavaScript (see
[Page chrome](#page-chrome)) remains in the full website, which stays the
`blueprint-site-full` artifact.
