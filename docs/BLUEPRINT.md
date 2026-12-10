# Building and maintaining the dependency explorer

The explorer is a view of the maintained v2 libraries: `MathlibExt`,
`CSLibExt`, `PhyslibExt`, `Domains`, and `WantedExt`. The archived `v1/` package is outside
its scope.

What a PR may change in the graph, and how to expand a node, is in
[Graph rules](#graph-rules).

## Source ownership

- `blueprint/roadmap/`: committed mathematical articles and reading order.
- `blueprint/links/`: literature-links annotations associating articles with
  Lean declarations, stable article IDs, and navigation metadata.
- `scripts/taxonomy.json` and `blueprint/atlas.json`: subject organization.
- Card records in `blueprint/links/`, and the move ledger, `scripts/card-moves.jsonl` and the fragments of
  `scripts/card-moves.d/`: the cards readers navigate by, and the addresses moves retire ([cards.md](cards.md)).
- `scripts/mathgraph-map.jsonl`: the mathgraph results imported and the page
  each was written at ([mathgraph-import.md](mathgraph-import.md#the-map)).
- Lean sources: declaration kinds and statement/proof status.
- Compiled Lean: dependencies of declarations' types and values. The values of
  `def`, `abbrev` and `inductive` declarations, and of `instance` declarations
  of classes of data, which Lean compiles to definitions (bodies and
  constructors), contribute statement dependencies. Theorem proofs, including
  those of `instance` declarations of propositions, which Lean compiles to
  theorems, and `opaque` bodies (`partial def` included) contribute proof
  dependencies only: Lean cannot unfold them, so no statement that uses the
  constant can depend on them.
- AutoformBot: renderer and shared interactive graph viewer, installed at the
  reviewed full commit in `.github/autoform-ref`.

The HTML site, compiled dependency dump, `site-src/`, and `site/` are build
outputs, not committed sources.

The article corpus preserves the wiki's edited prose. It is not an
assertion that every article matches the latest Lean statement. Declaration
and docstring changes should be reviewed with the sync report below.

## Graph rules

These rules apply to any PR that changes the graph: `blueprint/roadmap/`,
`blueprint/links/`, `blueprint/atlas.json`, `blueprint/coverage/`,
`scripts/taxonomy.json`, `scripts/wiki-sync.json`, `scripts/card-moves.jsonl`,
`scripts/card-moves.d/` or `scripts/mathgraph-map.jsonl`. They add only what ATLAS
needs to AutoformBot's
[blueprint format](https://github.com/facebookresearch/autoform-bot/blob/b1fe52ba726bb675d9c974203fce427fe4927ff9/autoform_cli/reference/blueprint-format.md),
at the commit in `.github/autoform-ref`; where ATLAS needs something the
format lacks, open an AutoformBot issue rather than diverge.

The rules are normative: every graph PR is held against them, by its author
and by its reviewers
([Wiki and graph PRs](contributing/reviewing.md#wiki-and-graph-prs)).
[Writing pages](#writing-pages),
[Nodes still to expand](#nodes-still-to-expand),
[Placing pages](#placing-pages) and [Cards](#cards) need a reader's judgment.
[What the tools own](#what-the-tools-own) is the mechanical layer, and
[Procedures](#procedures) gives the steps. How to open a graph PR is in
[CONTRIBUTING.md](contributing/working.md#graph-prs).

### Writing pages

- **State what the declaration states.** Give every hypothesis and convention
  that changes the meaning (`x / 0 = 0`, truncated subtraction, a `[NeZero q]`
  argument, a list's default entry). A fix to a statement also goes into the
  Lean docstring on `main`, in the same PR or a linked issue, since the sync
  reports drift only one way. When the declaration is false, vacuous,
  unsatisfiable, mis-specified or private, the page states the source's
  mathematics and holds the declaration back, as
  [Maintaining articles](#maintaining-articles) describes.
- **Keep a linked page to its declaration.** A linked page's statement states
  exactly what its declaration states, and a page links a declaration only when
  the declaration states the page's main result: never move a main result into
  the Remarks to fit a link; leave the page planned, or unlink it
  ([Maintaining articles](#maintaining-articles)). What the page's sources claim
  beyond it stays on the page, in a paragraph under `## Remarks` that opens
  "The source's claims beyond the statement above." The paragraph only quotes:
  each claim verbatim and credited to its source with a locator, and, when no
  source that makes it settles it (Rest on settled sources, below), followed by
  a note saying so, such as "The source is a preprint; no published version is
  listed."; it states nothing of the page's own and is no `## Expansion`. This
  note replaces "The source is an unrefereed preprint." on new and touched
  pages; a page already on `main` switches at its next touch, with no sweep,
  and reviewers accept either note on an untouched page. Before writing the
  preprint note, check the Journal-ref and DOI fields of the arXiv abstract page
  and search the publisher: if a published version exists, cite it and add no
  preprint note. Where another page states
  a claim through its own declaration, link that page rather than quoting the
  claim. Any other clause, one that the declaration does not state and no source
  claims, such as a derivation or a counterexample, goes in the issue or pull
  request description, not on the page. This holds for a statement a pull
  request writes or changes; it does not sweep pages already on `main`. A page
  the sync writes takes its declaration's docstring as its statement, so such a
  docstring makes no mathematical claim beyond its declaration either. A Lean
  pull request that restates a linked declaration fixes its page so
  ([Say how a pull request touches the graph](contributing/working.md#say-how-a-pull-request-touches-the-graph)).
- **Be unambiguous.** A planned page, one with no Lean link (a held page
  included), states its result precisely enough that a reader knows exactly
  which statement is meant, and cites the source it follows. It is reviewed
  against that source as a linked page is reviewed against its declaration.
- **Rest on settled sources.** A planned page cites sources that settle its
  statement, a result or a definition: a statement is settled when settling
  sources support each of its clauses; one source need not support them all.
  Refereed work, however recent, and a published book, monograph or accepted
  thesis settle what they prove or define. A curated reference such as the
  Stacks Project, cited at a fixed version, settles what it proves or presents
  as established; a survey or lecture notes, published or not, settles what it
  presents as established; neither settles a statement whose only proof or
  definition is in other unrefereed work. A specification cited at a fixed
  version settles what it specifies. A complete, checked Lean proof settles
  what it proves, refereed or not: it has no `sorry` and uses no axioms beyond
  the standard `propext`, `Classical.choice` and `Quot.sound`. For a proof in
  this repository, that check is the axiom check of the required build; a proof
  elsewhere counts only when it is in a public library cited at a fixed
  version, with a documented check, a comparator or kernel check, that the
  proof proves a named Lean statement, such as Mathlib's `RiemannHypothesis`.
  Either way, such a proof settles exactly the statement it proves: when its
  Lean form is narrower than the page's statement, such as a special case or a
  restricted class, the page says that the statement is solved in that form
  only, and a refutation likewise settles only the form it refutes; when that
  form is a special case of the page's statement, the statement's refutation is
  a consequence (below). When the Lean statement proved differs in form from
  the page's statement or from the library's Lean statement of it, such as a
  `WantedExt` target against Mathlib's `RiemannHypothesis`, the page says which
  statement was proved, unless the two are shown equivalent in Lean or by a
  settling source. A page never says that Lean proves more than it does: it
  names exactly what the linked declarations prove. A paper accepted but not yet
  published settles what it proves when its acceptance is public, stated and
  dated: the authors' statement in the arXiv listing cited at a fixed version,
  or the journal's own list of accepted papers. The page then says so, as in
  `The arXiv listing states the paper was accepted to <journal> (arXiv:<id>v<k>, listing read <date>).`,
  or names the journal's list and the date it was read; it never calls the
  paper published and takes no preprint note. A consequence settled through
  such a paper may take a dated status line (below), which cites the source of
  the implication with its locator, and never says that this library proves it
  unless a linked declaration does.
  Other unrefereed work (a preprint, report, draft,
  manuscript, submission under review, online answer, blog post or talk), an
  open wiki such as Wikipedia or nLab, and a problem list such as the Kourovka
  Notebook settle nothing, at any version, though a page may cite them beside a
  settling source; no other source settles a statement either. A consequence of
  a settled statement is settled only by a source that settles the implication,
  as above, or by a complete, checked Lean proof of its own.
  One exception: a page that states a conjecture or open question as such is
  settled by the source that poses it, a problem list included; a page that
  states its resolution needs a source that settles the resolution. A status
  line on a page is dated, says how the result is known and cites its sources
  at fixed versions, so it stays true as the library changes (Prose is
  timeless); a quote that calls a question open may stay as dated history, and
  so may a neutral title. Leave a new planned page whose statement is not
  settled out of the pull request until it is; the pull request that later adds
  it cites the settling sources.
  Any clause whose mathematics a pull request adds or changes on a planned
  page rests on a settling source; leave out any that none supports. This rule
  does not sweep pages already on `main`: a clause whose mathematics a pull
  request leaves as it is stays, even if its wording is fixed, and so does the
  restatement that the pull request needs in order to hold a declaration back
  (State what the declaration states) or to unlink a page whose declaration
  was removed with no successor ([Maintaining
  articles](#maintaining-articles)). Any other clause that the pull request
  adds or changes on a page already on `main` rests on a settling source. A
  reviewer may open a page-problem issue for an unsettled clause in either.
  A pull request already approved is not reopened for a status update: the
  update to its pages comes in a follow-up pull request.
  The rule covers statement pages with no Lean link, held pages included;
  folder pages are outside it, and a card's folder page follows
  [cards.md](cards.md).
- **Leave no gaps.** A planned page writes its own `## Depends on` and
  `## Proof depends on`: nothing else records its prerequisites, and they
  count toward its readiness. It links a
  declaration only once that declaration states what the page does and its
  Lean records the page's prerequisites (see
  [Expanding a node](#expanding-a-node)). Until then it stays unlinked, even
  if a declaration for it already exists; once linked it drops its own
  dependency sections.
- **Count what is not yet in Lean.** A planned page that states a result is a
  statement not yet in Lean, and Autoform counts it as one once it has a
  `kind`, which `lean-facts` gives it at build time: a held page takes that of
  the declaration it holds back, as a linked page would get it (a
  `theorem_wanted` is a theorem), except that a page stating a result held back
  as a definition (a `def` of a proposition, say) records `theorem` or `lemma`,
  which it takes instead; any other page that builds with no Lean link takes
  the kind its annotation records, as
  `"extensions": {"org.atlas-wiki": {"kind": "theorem"}}` (or `lemma`, `def`,
  `abbrev`, `instance`, `structure`, `class`, `inductive` or `opaque`). A held
  definition may so become a theorem, never a held theorem a definition:
  `lean-facts` refuses any other kind a held page records, and any value that
  is not a kind, such as a misspelt one. A page
  whose row still names a declaration of this project in a Lean link, as a
  reference, gets none, as Autoform would take that declaration for the
  page's own. Its readiness is Autoform's, from the prerequisites it lists:
  ready to state, planned, or not ready when marked `not_ready`; its topic does
  not read fully proved while it remains, and once ready it is a task. So such
  a page lists under `## Depends on` every page its statement uses, planned
  ones included. A page whose main statement defines an object, and which
  also proves results about it, records a definition kind and counts once; it
  links a declaration only once that declaration states the whole page (Leave
  no gaps), and its results count each only on pages of their own. A page
  whose main statement is a result records `theorem` or `lemma`, even if it
  first defines notation. An exposition records no kind, as
  Autoform's format gives it no declaration, and nothing counts it. A page
  whose result the Lean states under a declaration it does not link is
  relinked to it rather than given a kind.
- **One page per result.** Search the vault and pinned Mathlib before adding a
  page, and link an existing one instead of restating it. Pages for documented
  declarations come from `sync_wiki.py declarations`, then may be edited; a
  hand-written second page splits the node in two. When Lean states the same
  result more than once, the page credits one declaration and its row lists the
  others under `duplicates`, which get no page and whose uses count as uses of
  the page ([Maintaining articles](#maintaining-articles)).
- **Prose is timeless.** Don't describe the library's state ("the Lean proof",
  "not formalized yet"): it goes stale as the Lean changes, and the site shows
  status already. A dated status line that says how a result is known, with its
  sources at fixed versions (Rest on settled sources), is not such prose.
- **`## Informally uses` records the source's proof, not readiness.** It lists
  only results the cited proof uses but the Lean need not; what the statement
  needs goes in the prose, and one the Lean also uses is redundant, not a
  finding. It links an existing page, never the page itself, closes no cycle,
  and never counts toward readiness.

### Nodes still to expand

- **Mark a node still to break down `not_ready`.** It is a planned article,
  not a folder page, whose annotation carries
  `"extensions": {"org.autoform": {"not_ready": true}}`. Its page says what
  the node covers, which sources it follows, and what a good expansion
  contains. Autoform never lists it as a task and counts it in its scope's
  status, so a folder still to expand does not look finished.
- **An expansion replaces the node** with pages beside it that together cover
  its mathematics at a sensible granularity, deletes the node's page and
  annotation (its `id` is never reused) and records its retirement in the move
  ledger, and repoints every link to it. A new
  page that is still high-level is a new marked node. Follow
  [Expanding a node](#expanding-a-node), which says when a new page may
  become a wanted statement.

### Placing pages

- **A page sits where `scripts/taxonomy.json` places it:** subject, field,
  optional subfields, each of which may hold subfields of its own, then topic
  folders; a placement names a field or a subfield at any depth. A subject
  with fields holds only field folders, regions only group subjects on the
  root page, and
  `not-yet-classified/` holds modules the taxonomy has not placed yet. The
  taxonomy is the one record of the hierarchy; the generator and the sync
  follow it. A topic folder, or a folder inside one, may be a card
  ([Cards](#cards)), which groups pages below the place the taxonomy gives
  their module.
- **Every page and subfolder is listed on its folder page** (`README.md`).
  The lists are the site's navigation and reading order: an unlisted
  statement appears only under "Other statements", and an unlisted planned
  page or subfolder does not appear in its chapter at all.
- **Each page has one annotation,** in `blueprint/links/<Subject>.jsonl`
  (`roadmap.jsonl` for the root page), naming at most one Lean declaration;
  otherwise Autoform's status for it is ambiguous. `autoform links set` does
  not write these per-subject files.
- **Moving a module or folder changes `scripts/taxonomy.json` in the same
  PR,** or the next sync and the next generated layout follow the old place.
  See [Moving a page](#moving-a-page). Moving pages into a card inside their
  topic is not a taxonomy change; it is recorded in the move ledger
  ([Cards](#cards)). A Lean pull request that moves a module's declarations to
  a new module leaves this to the next
  [graph-sync batch](#graph-sync-batches), which gives the new module their
  place when they keep their names.

### Library navigation

The roadmap root also has `Domains`, `CSLibExt`, and `PhyslibExt` entry points.
They link to the authored `## Library navigation` section at the end of
`blueprint/coverage/README.md`, whose links lead to canonical roadmap articles.
These are code-library navigation, not mathematical regions, extra result nodes,
or library-filtered progress totals. Mathematical subjects can contain results
from several code libraries; classify an implemented entry by its actual source
module, not its declaration namespace or subject. Label planned destinations
and related prerequisites separately from implemented entries.

The coverage table remains generated. `generate_wiki.generate()` preserves only
the authored library-navigation section when it generates coverage, including
when `sync_wiki.refresh_catalog()` refreshes the catalog. Keep the section's
three library headings at level three and any grouping below them. Use the exact
`## Library navigation` heading. Regeneration rejects additional level-two
sections and unparsed library-navigation headings before writing the catalog.
Do not edit generated counts or add another `Library navigation` section.

### Cards

- **A card is a folder whose folder page's annotation carries a card record**
  (`extensions["org.atlas-wiki"]["card"]`), as [cards.md](cards.md) gives it:
  a concept or a result, its main statement's `id`, a reviewed importance and
  level. Its folder page credits no declaration and writes no dependency
  section; its pages are its statements, 1 to 24, each listed once under
  `## Statements` with the main statement first, and an `## Idea` explains it
  to a learner. Readers navigate by concepts and named results, not by Lean
  declarations; keeping the card uncredited keeps Autoform's counts, readiness
  and tasks on the statements.
- **Links between cards go only under `## Background`** and are teaching
  links; elsewhere a card links another card's main statement. Every card
  edge is derived from the statements, with witnesses, which keeps the card
  map honest about what uses what.
- **A move that retires an address goes into a new fragment of the move
  ledger,** `scripts/card-moves.d/<stamp>-<slug>.jsonl`, which
  `python scripts/card_moves.py new-moves <slug>` starts; one fragment holds a PR's
  rows, in the order they happened, and a page gets an `id` before it moves; so
  does the retirement of a card or of a statement page, with what replaces it.
  Never edit `scripts/card-moves.jsonl`, which is frozen, or a merged fragment
  ([cards.md](cards.md#move-ledger)). `scripts/cards.py check` must pass.
- **A planned page may record its counterparts,** the Mathlib or ATLAS
  declarations that state its result or a close form, with how each compares
  ([cards.md](cards.md#counterparts)). Each is verified clause by clause against
  its declaration before it is written; it is data only, and gives no credit,
  makes no edge and never changes readiness.

### What the tools own

The tools write these, so they are never edited or committed by hand:

- `## Depends on` and `## Proof depends on` on a page linked to a declaration,
  of ATLAS or of Mathlib (an annotation with an `object`, or the module and
  name an earlier sync wrote): `sync_wiki.py lean-facts` writes them from the
  compiled Lean, those between ATLAS and Mathlib-credited pages from the
  Mathlib registry ([Mathlib-credited pages](#mathlib-credited-pages)).
- What `lean-facts` writes into rows at build time: `kind` and `status`; the
  Lean link of the declaration a row an earlier sync wrote with only a module
  and a name stands for; and, when a page's declaration is gone, the edits that
  unlink it: the link naming it, or a Mathlib link and the `mathlib` flag,
  removed, the row's other declarations of this project made references
  (`role: uses`), the module and name retired, and an empty `object` or
  `"mathlib": false` where a link or flag the folder defaults give must be
  masked.
- Build outputs, which are never committed: `lean-facts` output, `site-src/`,
  `site/`, the dependency dump.

`lean-facts` runs only on a clean checkout: it refuses when `blueprint/`
differs from HEAD (a file changed, staged, deleted or untracked there), its own
output of an earlier run included, so that every run derives its writes from the
authored rows and pages. Run the build's steps in a fresh, disposable checkout or
worktree, as the wiki job does, after saving or stashing your own work. Only in a
disposable checkout, and after reviewing any untracked files there, restore
`blueprint/` with `git restore --source=HEAD --staged --worktree -- blueprint` (or
`git checkout HEAD -- blueprint`), also after a run that failed part-way.
`declarations` and `ids`, which write committed rows, refuse rows that carry
`kind` or `status` (a check of those two fields, not of every edit lean-facts
makes), and the wiki tests fail on a committed row that carries them.
- `scripts/wiki-sync.json` and `blueprint/atlas.json`, which change only as
  [Maintaining articles](#maintaining-articles) describes.
- `scripts/mathgraph-map.jsonl`, to which `import_mathgraph.py` appends a line
  for each page it imports ([mathgraph-import.md](mathgraph-import.md#the-map)).

Each annotation has an `id` (`af_` and 24 hex digits) that is unique and never
changes; `autoform work` refuses an unfinished formalizable leaf without one,
so one such row stops the task list. `sync_wiki.py declarations` gives each row
it adds an `id`, and `sync_wiki.py ids` gives one to every row that has none,
such as a row written by hand; the wiki tests fail on a row without one.

CI's required `check the graph` job runs `autoform check blueprint` on the
committed graph, which fails on cycles, dangling dependency targets and missing
declarations. Nothing runs `autoform audit` in CI;
authors may run `autoform audit blueprint --lean-root .`, and reviewers still
check what it reports, such as overfull folders (`overfull-container`) and two
pages for one declaration (`duplicate-lean-target`). `autoform work` lists the
tasks once `lean-facts` has run. The wiki build writes that list, with the
commit and the Autoform pin, to `tasks.json`: the site publishes it after each
`main` build, at <https://facebookresearch.github.io/atlas-lean/tasks.json>, and
every build of the wiki keeps it as the `tasks` artifact. CONTRIBUTING.md says
how to [pick a task](contributing/picking-work.md#picking-a-task).

### Procedures

#### Moving a page

Move it with `autoform move`, which rewrites the links. In the same PR, change
`scripts/taxonomy.json` when the move changes where the taxonomy places the
module or folder, list the page on its new folder page, and, across subjects,
move its annotation to the new subject's links file, which `autoform move` does
not do. A move into a card inside the page's topic leaves the taxonomy as it is;
record it in the PR's fragment of the move ledger instead ([Cards](#cards)). A
folder that a placement names with `"folder"` keeps its name: a PR that moves,
renames or deletes it changes that key in the same PR, as the sync and the
batch stop on a named folder that is not there, and a test checks it.

To regroup an overfull folder, `scripts/regroup_folder.py` takes these steps
for a whole group of entries: `nest FOLDER ENTRY... --title TITLE` moves the
entries named into a new folder below FOLDER, `parts FOLDER` splits all its
entries into `part-NN/` folders as `generate_wiki.py` lays out parts, and
`by-module FOLDER` gives each Lean module with two or more of a topic folder's
pages a folder of its own, counting only pages that credit a declaration
Autoform's index resolves. It moves each entry with `autoform move`, writes the
new folder pages and their rows, lists the moved entries on the new page in
the order FOLDER listed them, adds a row to the move ledger for every page and
folder that moves, makes a folder nested in a field or a subfield a subfield in
`scripts/taxonomy.json` and moves the placements of the topics it takes there
(it refuses a nest that would leave a page of a moved placement behind), then
runs `card_moves.py check` and `autoform check`. `--base` (`origin/main` by
default) must be in the branch: merge it first. A run writes its own fragment;
to add to one, name it with `--fragment NAME`, never one that a remote's main
branch (`origin/main`, a fork's `upstream/main`) has. One fragment holds a PR's
rows, so a second run in a PR refuses without `--fragment`, pushed or not. A
remote without a main branch makes appending refuse. It refuses while a merge, cherry-pick, revert or
rebase is in progress (finish or abort it first), and one started during a run
is not supported.
`--dry-run` prints the moves and the ledger rows and writes nothing. An apply
stopped part way, by an error, Ctrl-C, SIGTERM or SIGHUP (unless ignored, as
under `nohup`), puts back what it wrote, except files someone else changed
meanwhile, which it leaves and names; `kill -9` or a crash is not rolled back.
A final check that fails leaves the regroup in place for inspection. What to
group and the new folder's title stay the editor's choice.

#### Expanding a node

1. Add the new pages beside the node and list them on the folder page. Move
   the node's prose and sources to the folder page or the new pages.
2. Delete the node's page and annotation, and add the retirement row to the
   PR's fragment of the move ledger (`python scripts/card_moves.py new-moves
   <slug>` starts one), `{"statement": "<its id>", "page": "<its path>",
   "replaced_by": "<the id of the new page or folder page a reader should go
   to>"}` ([cards.md](cards.md#move-ledger)), so that its address keeps
   leading somewhere and its id is never reused. Repoint every link to
   it, under `## Depends on`, `## Proof depends on` or `## Informally uses`, to
   the new pages that link actually needs. `autoform check` fails on a link
   left under the first two but only warns under `## Informally uses`.
3. Give each new page the node's prerequisites it still needs; order among new
   planned pages goes in their own `## Depends on`.
4. Make a low-level page a `theorem_wanted` or `def_wanted` statement, with a
   docstring, in `WantedExt` only when each statement prerequisite appears in
   its Lean statement and each proof prerequisite is already proved: a wanted
   statement has no proof edges, and `lean-facts` replaces hand-written ones,
   so one made too early looks ready. Until then it stays a planned page with
   its own dependency sections. Put a wanted statement in a module whose pages
   that folder holds, or place a new module there in `scripts/taxonomy.json` in
   the same PR; its page then comes from the sync.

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
first failing command without changing your shell's options. `lean-facts` updates the local articles and
annotations for rendering: run it in a disposable checkout, never commit those derived changes, and run it
again only on a clean one ([What the tools own](#what-the-tools-own)). Because the
rendered blueprint then differs from the commit, `autoform render` leaves out
each page's link to its Markdown source; restoring those links is tracked in
[#4993](https://github.com/facebookresearch/atlas-lean/issues/4993). Missing
compiled modules or import collisions fail the workflow rather than silently
publishing a partial graph. The ordinary repository CI remains the authority
for the libraries' build and trust-policy checks; it also imports the same modules
together (`scripts/check_declaration_collisions.sh`), so a pull request that adds a
colliding declaration fails there.

### Checking a pull request's pages

`scripts/check_pages.py` checks, in seconds to a few minutes, what a change does
to the pages, annotation rows, move-ledger fragments and linked Lean declarations
it touches, without the Lean build or the site that the wiki job needs. It reads
both commits from Git's objects only and runs nothing of them, and it reports
only what the change introduces: a problem the base already had is left out. On
your branch, once your work is committed (it reads commits, not the working
tree), with the Python environment above:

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
first 100 findings, errors first, then how many pages, rows, ledger rows and Lean
modules it checked and how long it took, and exits 1 on an error and 2 when it
cannot run.

Errors are what the site's build fails on or publishes broken, or what stops the
next graph-sync batch, on the pages and rows the change touches:

- a page Autoform's check of what the site may publish refuses, so the site
  shows it as typed; a page that is a symbolic link, or in a folder that is one;
- a math delimiter that does not pair;
- a link on a changed page, as the site renders it, to a file the head lacks,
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
  [card rules](cards.md#a-card-is-a-folder) that need no build;
- an emptied folder whose folder page goes while a ledger row leaves an address
  below it: the card check then needs the site to keep a route for it;
- a `_defaults.json` that differs from the checkout's;
- a math span on a changed page that opens or closes on a space;
- a docstring the change adds or edits whose page the next graph-sync batch
  would write with such a span or delimiter;
- "linked page not updated": a page whose declaration's statement or docstring
  the change edits while it leaves the page as it was. Check that the page
  still states what the declaration states; if not, fix it as
  [Say how a pull request touches the graph](contributing/working.md#say-how-a-pull-request-touches-the-graph)
  says. A definition's, a structure's, a class's or an inductive type's
  statement is its value, fields or constructors too, but for the proofs in
  them (a definition's value that a tactic block builds is no proof), and names
  are compared up to their namespaces;
- a page over 250 KB, or with a paragraph longer than 20,000 characters or with
  more than 3,000 links, which it does not read, and such a page left as it was
  that may link to what the change removes.

Run it in a clone that has the blobs of both commits. It never fetches a
missing object: it refuses a partial clone (`git clone --filter=blob:none`)
before reading anything, whatever git's version, and exits 2, saying it needs
such a clone.

It does not replace the site's build: what needs the compiled Lean (dependencies,
`lean-facts`, the strict card check against the extraction, `autoform check`) and
the rendered site as a whole stay that build's and `check the graph`'s. It reads
rows with the checkout's annotation reader and renders with the checkout's
`website/mkdocs.yml`, so run it from `main`.

The advisory `graph sync` job runs it on every pull request and merge group, in
a step after its sync check, against the commit that check compares with: a
pull request's merge commit against its first parent, a merge group against the
queue's base. The step only reports, and cannot fail the job: its findings go to
the job's summary, and its report to the `graph-sync` artifact, as
`check-pages.json` and `check-pages.txt`. It runs the change's own copy of the
check, so on a pull request that edits `scripts/check_pages.py` or a script it
imports, a reviewer runs `main`'s copy over the merge commit, as above, rather
than reading the job's result.

## The Mathlib layer

The graph's Mathlib layer has a node for each Mathlib declaration a
mathematician could cite, statement and proof edges between them with the
semantics above, bridge edges from the articles to the Mathlib nodes they use,
and each node's topic from the `Mathlib/...` keys of `scripts/taxonomy.json`.
[`mathlib-layer.md`](mathlib-layer.md) gives the node rules and the files. Like
the dependency dump, it is a build output: the workflow's `build the Mathlib
layer` job builds it beside `build the wiki`. It restores the same builds,
builds what they lack and makes the v2 extraction as `build the wiki` does,
then dumps the v2 declarations with their Mathlib uses, which it keeps as the
`v2-mathlib-dump` artifact. It uploads the layer as the `mathlib-graph`
artifact. The edges of the site's own Mathlib-credited pages come from the wiki
job's registry ([Mathlib-credited pages](#mathlib-credited-pages)), not from
this layer. A failure fails that job's check only; it never holds back the site
or its deployment, which do not read the layer. The dump of the Mathlib
declarations and the graph `graph` builds from it depend only on the pins and
the scripts that make them: runs other than PRs keep them in a
`mathlib-graph-*` cache, and a run that restores it skips them. `stats`
therefore takes the layer's ATLAS commit from the v2 dump. After the build and
the v2 extraction above:

```sh
python scripts/extract_mathlib_graph.py dump mathlib-graph/mathlib-dump.jsonl.gz
python scripts/extract_mathlib_graph.py dump --modules v2-modules.txt \
  --keep Mathlib,MathlibExt,CSLibExt,PhyslibExt,Domains,WantedExt \
  mathlib-graph/v2-mathlib-dump.jsonl.gz
python scripts/extract_mathlib_graph.py graph \
  mathlib-graph/mathlib-dump.jsonl.gz mathlib-graph
python scripts/extract_mathlib_graph.py bridge \
  mathlib-graph/v2-mathlib-dump.jsonl.gz mathlib-graph \
  --mathlib-dump mathlib-graph/mathlib-dump.jsonl.gz \
  --check-v2 build/lean-dependencies.json
python scripts/extract_mathlib_graph.py join --strict mathlib-graph
python scripts/extract_mathlib_graph.py stats mathlib-graph
```

`dump` runs `scripts/dump_mathlib_dependencies.lean` in shards that each
import every listed module (about 9 GB each, mostly shared `.olean` pages);
`--jobs` sets how many run at once. `bridge` fails unless its articles and their
ATLAS-to-ATLAS edges are those of `build/lean-dependencies.json`. Given
taxonomy-shaped files, such as
classification proposals, `join` reads their placements instead of those of
`scripts/taxonomy.json`; `--strict` fails on a placement target that is neither
a field of `scripts/taxonomy.json` nor one the given proposals add.

## Mathlib pages

The full site, kept as the `blueprint-site-full` artifact, adds one page per
Mathlib module of the layer, grouped by topic, and its statement boxes list the
Mathlib declarations their Lean statement and proof use. GitHub Pages
publishes it under its 1 GB limit with its pages and the project map's data
stored gzipped, for the browser to inflate
([The GitHub Pages copy](#the-github-pages-copy)).
[`mathlib-pages.md`](mathlib-pages.md) describes the
pages and how an article links to a Mathlib declaration: to its source line at
the pinned revision, with its exact name as the link's title, which
`python scripts/mathlib_link.py` prints. They are build outputs too, written
from the built site and the layer:

```sh
python -m unittest scripts.test_build_mathlib_pages
python scripts/build_mathlib_pages.py build site mathlib-graph site-full
python scripts/build_mathlib_pages.py check site mathlib-graph site-full
```

## Maintaining articles

A Lean pull request runs no sync: the next
[graph-sync batch](#graph-sync-batches) runs it over all the Lean merged since
the last batch, and so writes what each Lean pull request's own run would
([Lean pull requests and graph pull requests](contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
It makes only the edits the errors below ask for, and fixes by hand each linked
page whose declaration it restates ([Writing pages](#writing-pages)). A graph
pull request that changes the Lean, such as an expansion that adds wanted
statements, runs the sync scoped to its own changes, from the commit its branch
starts at on the branch it targets (here `main`, with `origin` this repository),
and commits what it writes:

```sh
python scripts/sync_wiki.py declarations --base "$(git merge-base origin/main HEAD)"
```

Its own declarations are those its Lean adds, documents, makes public or no
longer deprecates, compared with the Lean at the base; both are read with the
working tree's tools and taxonomy. Each of them that has no page gets one from
its docstring, laid out as below, and its annotation row goes among the rows of
its links file in path order, so that pull requests that add pages in different
places add lines in different places. A folder the run makes gets none of the
part folders `generate_wiki.py` would split it into, and where a part lists a
page or a folder the run adds, the run refreshes that part's copy on its
parent's page. In `scripts/wiki-sync.json` the run changes only the entries the
whole run below would change because of the pull request: the digests of its
own declarations and of those whose docstring it edits, and the entries of
those it removes. It lists the pages whose declaration's docstring the pull
request edits or removes, to check. It writes no page for any other
declaration, such as an older documented one of a module the changes touch, and
leaves `blueprint/atlas.json` and `blueprint/coverage/README.md` to the run
over the whole project.

A link the changes leave naming a declaration the Lean no longer has, and a
held marker they leave unusable, are errors, and the run then writes nothing:
relink the row to the declaration's successor and keep its article id, or, in
a graph pull request, remove the link and keep the page as a planned page
([Writing pages](#writing-pages)); a Lean pull request leaves a page whose own
declaration goes with no successor to a graph pull request
([Say how a pull request touches the graph](contributing/working.md#say-how-a-pull-request-touches-the-graph)). So is a row the build refuses ([Mathlib-credited
pages](#mathlib-credited-pages)) that the changes add, as is a symbolic link
among the files the run reads (the wiki, the Lean libraries, the baseline and
the other graph files, the site configuration), since a read or write through
it could lead anywhere, a line of a links file that is no JSON object, and Lean
staged otherwise than the working tree has it; a refused row the base already
had stops a run that has something to write. A row of one of its declarations whose page is missing, or reached
through a link, is an error too, as is such a page, or a folder the pull
request adds on its way up to the roadmap's own page, that its folder page does
not list, or whose folder page or annotation row is missing. A second run
writes nothing.

With `--check`, the run writes nothing. It prints first whether the pull
request is in step, exiting 1 when it is not, with the command that brings it
in step, and whether the pull request's wiki changes are exactly what that
command writes on the base's wiki, file contents and executable bits: a fresh
article id on a new row counts as the same, and every row the base has must
keep its bytes. It reads the working tree; where the index holds a file
otherwise than the working tree, staged by hand, it asks for the two to agree
first, since a commit may take either. `--report FILE` also writes the findings
as JSON. The `graph
sync` check runs it on every pull request and merge group, and only reports for
now ([GitHub Actions and publication](#github-actions-and-publication)). Of a
Lean pull request, whose wiki changes are at most edits to links files and to
existing pages, and of a merge group, it asks only for what the errors above
name: their missing pages, digests and part lists are the next batch's. It still
lists the pages whose declaration's docstring changed, for the pull request's
reviewer to check.

After an upstream merge, a maintainer runs the sync over the whole project:

```sh
python scripts/sync_wiki.py declarations
```

Run this deliberately after Lean updates, review its additions, and commit
only the editorial/source changes. It creates pages for new documented
non-deprecated declarations, preserves existing article prose, and reports
removed declarations and changed docstrings. Those pages include the ones of the
declarations a graph-sync batch withheld for a planned page still waiting for an
editor ([Graph-sync batches](#graph-sync-batches)): link those planned pages
first, or leave what it writes for them out. It never places a new page in a
card or below one: such a page goes to the card's parent folder and is listed
as unassigned, for an editor to place in a card, and no new page takes the name
of a folder or an address the move ledger records. It also refreshes
the source-derived area catalog and coverage metadata without replacing article
prose. A row the build refuses ([Mathlib-credited
pages](#mathlib-credited-pages)), such as a flagged row that also names a
declaration of this project, is reported as an error, and the run then writes
nothing: such a row neither keeps a declaration from its page nor places one.
It edits within a folder page only where every line of the page is simple: a
blank line, a heading, a single-line `- [title](page)` item with plain text
after it, or a line of plain text that opens no other block, with no item next to
text. On any other page, a new page's item goes at the end, after a blank line,
and is reported for an editor to place; a page with raw HTML or a code fence is
left as it is and the new page reported as an error. A part list
on a page that is not simple is left as it is and reported too. Every edit is
checked before it is written: Autoform's check of what the site may publish
must pass on the page, as `autoform render` would otherwise show it as typed,
with no link, and the text it publishes is rendered with the site's Markdown
extensions, read from `website/mkdocs.yml`, and read as a browser builds the
page. An edit that would lose a link, move a heading or its id, or not show the
new link where it belongs is left out and reported the same way, and a line of a
part list that the refresh replaces or removes is reported when it differs from
the part's own entries.

An annotation can hold its declaration back: its page states the mathematics
while the declaration is false, vacuous or otherwise does not say it, or the
declaration is private. The row then has no `object` and names the declaration
under `org.atlas-wiki`, as `"held": {"declaration": "<Lean name>", "reason":
"<false, vacuous, unsatisfiable, mis-specified, module-private or private by
design>", "issue": <number>}`, where `issue` is the issue, or a list of
issues, that tracks the Lean fix; a declaration private by design has none, and
its marker goes once the declaration is public. When a declaration has several
problems, `reason` names the one in its statement. `declarations` gives a held
declaration no page and lists it as held; `lean-facts` gives the held page the
declaration's kind, or the theorem kind a page stating a result held back as a
definition records, so it counts as a statement not yet in Lean
([Writing pages](#writing-pages)), private by design or not, unless
its marker is one `declarations` reports below, such as one naming a declaration
the Lean index does not resolve or that an earlier row holds back, whatever kind
the row records. In `declarations`, a marker that names no declaration, sits on a
linked row, names a declaration the Lean index does not resolve, or holds back
a declaration that another row links or holds is reported as an error, and the
run then writes nothing. The build's own steps (the extraction,
`lean-facts` and the cards) likewise refuse, before writing, a held row that
credits a declaration, of this project or of Mathlib, and a held declaration
that another row credits. Relink the page once every listed issue
is fixed and the declaration states what the page does: restore its `object`
and remove `held`.

When Lean states a page's result in several declarations, the page credits one
of them, and its row lists the others under `org.atlas-wiki`, as `"duplicates":
["<Lean name>", ...]`. A duplicate is no credit: the row still credits one
declaration. `declarations` gives a duplicate no page and lists it as a
duplicate. The extraction counts another page's use of a duplicate as a use of
the page's declaration, so that page depends on the page. To the declaration
itself, its duplicate is part of it. The page depends on what the duplicate
uses, as for an undocumented declaration, and never on itself. Where the
declaration names the duplicate itself, it also names what the duplicate names,
a Mathlib-credited declaration included. The row's own `object` credits a
declaration of this project, and the end that credits it names it itself: one
the links folder's defaults fill in counts for none, and so does one only a
reference names. An unlinked, planned, held or Mathlib-credited row lists none.
Each name is given once, and holds no control character, as no Lean name does.
It is not the row's own declaration, and no other row links it, holds it back or
lists it. `declarations` reports any
other list as an error and then writes nothing; a pull request's run stops only
on a list its changes break, as for a held marker. The extraction also writes
nothing when a page stands for a duplicate, when two private declarations share
the name of a duplicate or of the page's declaration, or when its dump lacks
either of them while the Lean sources still declare it, whatever became of the
other. A Lean change that deletes or renames a duplicate, or the page's
declaration, fails no build: the extraction warns, naming both, and a use of the
duplicate then counts for no page. `declarations` and `lean-facts` list such a
stale entry for an editor. A pull request's run stops on one its changes add or
change, such as a duplicate listed on a row whose declaration the Lean no longer
has. Drop the entry, or relink the page, keeping the row's article id.

`scripts/wiki-sync.json` is the
reviewed docstring-digest baseline. Removed declarations' articles are kept
as unlinked mathematical articles during rendering until an editor resolves
the report; no old Lean-source link is fabricated. Unlinking takes out the Lean
links that name the removed declaration, with its kind and status; the row's
other declarations of this project stay as references (role `uses`), so that
none of them takes the page's credit, and its other links stay. A module and name
an earlier sync wrote on the row go too, so that no later pass reads the page as
another declaration's.

Every page under `blueprint/roadmap/` needs a row in `blueprint/links/`;
`lean-facts` fails on a page without one. A folder page takes the navigation of
its sibling folders. A display formula `$$…$$` must be a Markdown block of its
own, with a blank line before and after it; inside a list item, indent it by
four spaces like the item's other paragraphs. Otherwise it renders as `$`,
inline math, `$`. The site check fails on such an unpaired delimiter, and on a
`$` attached to TeX-shaped text. Markdown drops the backslash of `\$`, so write
a literal dollar of that shape as `&#36;`, or inside inline code.

Changing AutoformBot requires a reviewed `.github/autoform-ref` update and
passing tests. The workflow has no automatic pin push, upstream-sync bot,
model-driven audit, or required personal token.

### Graph-sync batches

A graph-sync batch is one pull request that brings the wiki in step with all
the Lean merged into `main` since the last batch. For each documented
declaration merged without a page it adds the page and its annotation row and
lists the page on its folder page; it writes the docstring digests the scoped
sync writes; it places new modules in `scripts/taxonomy.json` and drops the
places of modules that are gone; and it links a planned page that a merged
pull request's `Graph:` line names to that pull request's one candidate for it,
when it has exactly one. One batch is open at a time, made on a fresh
`main` every one or two hours by whoever runs the batches. So `main`'s graph
trails its Lean by about one batch, plus the batch's review and queue time.
The site builds from `main` every six hours, so a merge can wait about six
hours for the next scheduled run, plus build and publication time.

```sh
git fetch https://github.com/facebookresearch/atlas-lean.git main
git switch --detach FETCH_HEAD
python3 scripts/graph_batch.py make --body ../batch.md
```

`make` runs on a clean checkout, with Autoform and the site's Markdown installed
as for the sync ([Local environment and tests](#local-environment-and-tests)),
and reads the merged pull requests' descriptions and GitHub's rendering of them
with `gh`, logged in (`--bodies FILE` gives them as JSON instead; a description
given unrendered places or links nothing). It also reads those of the ranges of
the merged batches whose range reaches past its base, to count the pages they
left for an editor (below) when its description needs to: a `--bodies` file
lacking one of them makes `make` warn before the sync, and stop after its
commit if the description does need that range; without the file, `gh`
fetches them. Write the description outside the
checkout, as above: a file left in it stops the next `make`. It starts from
the commit the last batch brought the graph up to, which that batch's commit
names in a `Graph-sync-through:` trailer (`python3 scripts/graph_batch.py
base` prints it). The last batch is the newest merged pull request whose head
is a batch; a commit within a merged branch never counts. The first batch
gives its base with `--base`; a later one may give an earlier commit, never a
later one, which would skip Lean. Then it:

1. places each module that neither its own placement nor its folder's covers:
   as a merged pull request's `Place:` line asks, for a module that pull
   request's merge changed; else, for a module new since the base, where the
   module whose declarations it took, by name, is placed, as a proof takes the
   place of the wanted statement it moves. It never places a module that
   already has a page outside the topic it would get, since the sync moves no
   page: placing that one is a graph pull request that moves its pages too. A
   module it cannot place goes to its subject's `not-yet-classified/` folder,
   as the sync puts any unplaced module; one in a folder that is no subject
   gets no pages, and placing it later is a graph pull request that also runs
   the sync over the whole project ([Maintaining articles](#maintaining-articles))
   to write them. For the same reason it never places a module older than the
   base in such a folder, whose older declarations the scoped sync would leave
   without pages;
2. drops the placement of each module that no longer exists, as a file or as a
   folder;
3. links the planned pages that the merged pull requests' `Graph:` lines name,
   where it can tell which declaration states each, and withholds the pages of
   the declarations that may state one it cannot link (below);
4. runs the scoped sync over every Lean change since the base, on `main`'s wiki
   and baseline with those links, withholding those pages: from a local commit
   that has `main`'s tree, with the links, but the base's Lean;
5. commits all of it as one commit on top of `main`, with `Graph-sync-base:`
   and `Graph-sync-through:` trailers, a `Graph-sync-release:` trailer for each
   release and a `Graph-sync-held:` trailer for each held page (below), and
   checks that commit as `verify` does.

When the sync stops, nothing is committed. If it stops on something `main`
already carries, such as a `held` marker that names a declaration a Lean pull
request renamed, fix that on `main` first, in a graph pull request: every batch
from here would stop the same way. Nor is anything committed when a page the
batch writes holds a math delimiter that does not pair, which would fail the
site's build, and which the page did not have on `main`: `make` renders each
page it adds or changes, as Autoform publishes it, with the site's Markdown
(`website/mkdocs.yml`'s extensions), runs the site's own check for such a
delimiter (`scripts/check_blueprint_site.py`) on it, and names each page, with
the declaration whose docstring the page's text is, its file and its line. Fix
that docstring on `main` first, in a Lean pull request, with no space just
inside the `$` signs of a math span and a `$` that is no delimiter in code, and
make the batch after it. `make` also warns of a math span there that opens or
closes on a space, such as `$G = $`, which the site shows as typed though its
check lets it pass; the fix is the same. If the check after the commit fails,
`git reset --hard HEAD^` takes the commit away.

A `Place:` line, one per module in a pull request's description, reads
`Place: <module> -> <field>` or `Place: <module> -> <field> | <topic>`: the
module as `scripts/taxonomy.json` keys it, a path without `.lean`, and a field
or subfield of the taxonomy, such as `Algebra/rings-and-fields`. A topic is one
line of at most 160 characters with none of ``<>[]{}|`@#\``, no address
(`://`) and no math the site would not show as such, as its folder pages show
it. Without one, the module takes its docstring's `# ` heading, or else
its name (its folder's, for a name such as `Basic`), as its topic's title,
unless it takes declarations from a module placed in the same field, whose
topic it then joins. A line counts only for a module that its pull request's
merge changed and that nothing places yet. `make` reads the lines after the
merge, as untrusted text: only those that GitHub's rendering of the
description shows as lines of plain text in a top-level paragraph, not in a
code block, a list, a quotation, a table or a `<details>`, and none of a
description edited after its pull request merged, which no review of the merge
saw. A line it leaves out gets a note, unless a code block or a comment holds
it.

A pull request's `Graph:` line lists the article ids of the pages it proves,
fixes or extends ([Say how a pull request touches the
graph](contributing/working.md#say-how-a-pull-request-touches-the-graph)), and a Lean
pull request may not link a planned page itself. `make` reads those ids after
the merge as it reads `Place:` lines, and a line it leaves out gets a note, as
does a merged pull request whose description it does not have. For an id that
names a planned page of `main`, a page whose row has no Lean link, each pull
request that names it has as candidates the documented declarations its merge
adds, documents, makes public or undeprecates, compared with the merge's first
parent, whose sort fits the kind the page records: a theorem or a lemma for
`theorem` or `lemma`, a definition for any other kind. A candidate is in the
page's module or topic when the taxonomy, as the batch writes it, places the
candidate's module, by the module's own entry or its folder's, in the topic
whose folder holds the page, in it or in a part, a card or any folder within it;
a page right in a field's folder is in no topic here, as any topic of the field
could have put it there. The batch links the page when exactly one pull request
names it and exactly one of that pull request's candidates is in the page's
module or topic, which the batch would give a page and which may state no other
page a `Graph:` line names. It links no node still to expand, which an editor
expands or links ([Expanding a node](#expanding-a-node)); no page that holds a
declaration back; none that records no kind, as it cannot tell which sort of
declaration states it (a card's main statement, say, must be a definition or a
result, as its card says); none that records the kind `instance`, as an instance
gets no page and so is never a candidate; none whose own `## Depends on` or
`## Proof depends on` links any page, as the declaration's Lean must record the
page's prerequisites ([Writing pages](#writing-pages), "Leave no gaps") and the
batch cannot tell whether it does; none that Autoform cannot read, or whose
dependency sections the batch cannot drop exactly as Autoform reads them, such
as one under a heading in another case; none that its folder page does not list;
none whose row holds more than its subject, its id, its kind, its counterparts
and its seed (`seed`); and none when no row it can write credits the candidate,
as when the links folder's defaults credit otherwise. Linking writes what a
linked page needs, as an editor would ([Writing pages](#writing-pages)): the
page's row gets the Lean link the sync gives a row it writes, and loses the kind
and the counterparts a linked row does not carry; the page keeps its article id
and its text, and loses its own `## Depends on` and `## Proof depends on`, which
link nothing then and which `lean-facts` writes for a linked page from the Lean.
The sync then gives the declaration no page of its own and writes its docstring
digest.

When the batch cannot tell, it links nothing, and of the candidates it would
give a page it gives none to those in the page's module or topic, or to any of
them if none is there, of each pull request that names the page: it passes them
to the sync's `--withhold`, which records their docstring digests as it does a
held declaration's. Nothing in the wiki records that they were withheld: the
batch's description lists the page and those declarations for an editor, or how
many there are when it is too long, and `verify` on the batch prints them all.
The editor links the page to the one that states it, in a graph pull request,
and a batch made after that with `--base` set to the base of the batch that
withheld them gives the others their pages, as the page is no longer planned.

When the editor splits such a page instead, keeping the declaration that states
it and moving the rest to pages of their own, the split may need pages for some
of the declarations the batch withholds for it, which its dependents link.
`make --release AF@PR:STATING=DECL[,DECL...]` gives those pages while the page
stays planned and left for an editor: `AF` is the page's article id, `PR` the
open pull request that narrows the page and links it, `STATING` the declaration
it links the page to, which stays withheld, and each `DECL` a declaration the
batch withholds for the page that it gives a page all the same. A declaration
whose name holds a comma or a space cannot be released. `make` refuses, before
it writes anything, a release of a page it does not leave for an editor, or
released twice, or whose row at the base is no planned page's (a page created
after the base is released when the batch leaves it for an editor); of a
declaration it does not withhold for the page, such as one renamed since; of
`STATING` itself, or one it does not withhold for the page, or one that
another release names too or releases, as a declaration has one page; of a
declaration another page left for an editor withholds, unless it is released
for that page too; of a page created after the base whose article id a file
under `blueprint/links` holds at the base in any form, such as a row the batch
cannot read; or naming a pull request that has merged already. The commit records each
release in a `Graph-sync-release:` trailer, which `verify` reads to reproduce
the batch, and the description lists each page under "Planned pages released
for a split", with its pull request, the declaration it links the page to, the
declarations released and those still withheld, or, past the bound, how many
of each. The split pull request targets
`main`, and is open and approved before the batch merges: `make` cannot see a
review, and reminds the batch maker to confirm it. After the batch merges, each
split pull request is refreshed with `main` merged in, and approved again at its
new head before it is queued. The split edits the page's row, beside which the
batch may write a new row, and git takes two such changes as one conflict:
`make` and `verify` try that merge for each release, reading the links file as
the sync does, and `make`'s warning and the description name each split whose
refresh conflicts.

**Held pages.** `make --held FILE` takes a hold list: one article id a line,
`af_` and 24 lower-case hexadecimal digits, maybe followed by a `#` comment, with
blank lines and `#` comments between; any other line stops `make`. A planned
page on it that a merged pull request's `Graph:` line names is never linked,
whatever its candidates: the batch leaves it for an editor, with the reason that
it is on a hold list, and withholds its candidates as for any page it leaves so,
which still count as candidates of the other pages. `make` refuses a release of a
held page. The commit records each such page in a `Graph-sync-held:` trailer, in
the order of the article ids, and the description counts them; `verify`, of the
batch or of a refresh of it, and the description's count of what an earlier
batch left read the hold list from these trailers alone, and `verify` refuses a
batch whose trailers are not exactly the pages its link plan then holds. An id
on the list that no such line names, or that names no planned page, changes
nothing: with none held, the commit, its message and the description are as
without `--held`. Every batch trailer, base, through, release, held or
withheld, is read from the commit's trailer block, its last paragraph, as git
reads it: a line that looks like a trailer anywhere else in the message is
prose, and a block with a `Graph-sync-` key in any other spelling than
`make`'s, which git reads in any case, holds no trailer.

**Withheld declarations.** `make --withhold FILE` gives some declarations no
page by request, when their page cannot be written well yet: one Lean
declaration name a line, maybe followed by a `#` comment, with blank lines and
`#` comments between. The scoped sync withholds each, as it withholds the
candidates of a page left for an editor. `make` refuses a name that is no
declaration on the commit the batch is made on, that the batch withholds for a
planned page already, that the file names twice, that a `--release` gives a
page, or that the batch would give no new page anyway: one a page stands for, or
that is not documented. The commit records each in a `Graph-sync-withheld:`
trailer, sorted by name, and the description names them; `verify`, of the
batch or of a refresh of it, reads them from these trailers alone and takes no
file, and a trailing merge copies them with the batch's other trailers. A batch
made later with `--base` set to this one's base gives them their pages once
nothing withholds them, as for the candidates of a page left for an editor.

The held file lists the planned pages on the project's hold lists: every page
id named in the hold sections of the descriptions of pull requests #10721,
#15402, #10955 and #11008, read when the batch is made; the section's heading,
or the id's line, gives the reason it is held (a statement defect found in
review, a page awaiting a link to a split declaration, or a source still to be
checked). A held page keeps its planned status in the batch: it is not linked,
and the declarations that would state it are withheld. Once an id leaves its
list, after a source check or a review, or when its fix or link merges, later
batches treat its page by the usual rules.

When a candidate is gone or deprecated on `main` when the batch is made, as a
later pull request in the batch renamed it, the batch also withholds what the pull requests
that took it away added, in any module, of its sort, in the page's topic or in
the topic of the declaration it replaced (where its module's pages go), wherever
each goes after, one of which may be what it became, whatever else keeps the
page from being linked. It follows the candidate through the pull requests that
move it to another module, and what it became through later renames. When it was
the page's one candidate in its topic, or, with none there, its one candidate,
the batch links nothing either and lists the page for an editor. Until the
editor does, a later batch, which sees only the pull requests merged after its
own base, may link the page to a later pull request's one candidate in its
topic: the declarations withheld before then get their pages only from such a
batch. If none of them states the page, a graph pull request runs
`python3 scripts/sync_wiki.py declarations --base <that base>` and keeps only
what it writes for them. A run over the whole project, or from an older base,
writes their pages too, with those of every other documented declaration that
has none ([Maintaining articles](#maintaining-articles)): before it, link the
pages still waiting for an editor, or leave out what it writes for their
declarations. A planned page named with no candidate the batch would give a
page, and any id that names no planned page or that several rows have, changes
nothing, and the description lists it; the ids of pages linked already, the most
common, it lists by the pull request that names them.

A batch's description has `Graph: batch` and names no issue ([Graph
PRs](contributing/working.md#graph-prs)). `--body FILE` writes it: the placements,
each with where it comes from; the placements dropped; the planned pages linked,
each with its declaration, the kind the page recorded, the declaration's own and
the pull request whose `Graph:` line names it ("linked `af_…` (kind `k`) to
`Decl` (a Lean `kw`), from #N's `Graph:` line: `page`"); the planned pages left
for an editor, each with why, the pull requests that name it and the
declarations given no page; the new modules left unplaced, and the changed ones
that get no pages, in a folder with no subject; what `make` left for an editor
(lines it could not follow, modules it could not place); the sync's own items
for an editor, such as part-list lines its refresh replaced; the folders it
leaves with more articles directly in them than `autoform audit` allows
(`overfull-container`: 24, or 120 for a `navigation: module` page and 64 for the
roadmap's subject index, counted as Autoform counts them), those it takes past
their limit and those past it already that it adds to, which an editor regroups
in a graph pull request, as a batch is exactly what `make` writes; the pages
whose declaration's docstring changed while no pull request recorded its digest;
and the other pages `Graph:` lines name, left as they are. GitHub takes a
description of at most 65,536 characters, and the tools that open the pull
request may count bytes: while this one would hold 58,000 bytes or more in
UTF-8, the
list whose short form saves the most gives way to it, one list at a time, which
says how many entries the list holds and that `verify` prints them all. Before
any list loses an entry, the folders past Autoform's limit give way to a short
line each, with how many articles each holds, its limit and how many it held
before. The planned pages left for an editor give way last, once no other list
can: first to a line a page, with the pull requests that name it, the short
names of its reason and how many declarations the batch withholds for it, whose
names `verify` prints; then, still too long, the pages that an earlier merged
batch left the same way, for the same reason, withholding the same declarations
and named only by pull requests that batch covered, are counted under that
batch, while pages newly left, pages released for a split and pages whose
reason changed keep their lines; and last, each page is given by its article id
and the pull requests that name it, on a line for each kind of reason. That
list is the only record of the declarations a batch withholds, so no page goes
unaccounted for in it, and `verify` prints it in full. Once the description
fits, the lists that gave way take back their longer forms, the last to give
way first, as far as the bound allows. If the description still holds 58,000
bytes or more once every list has given way as far as it can, `make` stops with an
error: split the range, making the batch on a checkout of an earlier commit of `main`
(`git reset --hard HEAD^` takes the commit away), and the rest in the next
batch. Push the commit to a branch of its own and open the pull request with
that description.

`python3 scripts/graph_batch.py verify <commit>`, run from an up-to-date
checkout of `main` (it refuses to run from the batch itself, whose checkout's
scripts and history are the pull request's), checks that the commit is a batch
and exactly what `make` writes:

- one commit, with `make`'s message, on its `Graph-sync-through:` commit, that
  changes only the taxonomy, pages and folder pages, links files and the
  baseline. Both of its commits are among the states `main` has had, on its
  first-parent history, as `verify` runs the sync of the first;
- a base no later than where the last batch before it ended;
- its taxonomy `main`'s with the placements `make` computes applied, byte for
  byte;
- its wiki in step, with changes that are exactly what the scoped sync writes
  once the planned pages `make` links are linked, withholding the declarations
  it withholds, fresh article ids aside (the `--check` above). `verify` reads
  the `Graph:` lines again and links the pages itself, so a batch whose links
  differ fails.

From a newer `main`, it also checks that the batch still merges into it,
cleanly but for `scripts/wiki-sync.json` and `scripts/taxonomy.json` (see
refreshing a batch, below), placing each module once, and that the scoped check
finds nothing the merge breaks, such as a second page for one declaration.
Like `make`, it refuses
a batch with a page that holds a math delimiter that does not pair, and warns of
a math span that opens or closes on a space. Then it runs the sync as `make`
does and prints the description it recomputes, every list in full, with the
releases its `Graph-sync-release:` trailers state, each with the declaration
the split links the page to, and the pages its `Graph-sync-held:` trailers
hold; `--body FILE` writes the description as `make`
writes it, its longest lists in short form when it would be too long for
GitHub. When no form fits, `verify` says so and still passes, as the commit
checks; with `--body` it writes nothing and fails, as `make` does. Likewise, a
`--bodies` file that lacks an earlier batch's range leaves the description
uncounted, with a note, unless `--body` asks for that description.

The batch's reviewer runs `verify` on the exact head, from `main`:

```sh
git fetch https://github.com/facebookresearch/atlas-lean.git main refs/pull/<number>/head
git switch --detach FETCH_HEAD
python3 scripts/graph_batch.py verify <head commit>
```

and reads what it prints, not the pull request's description, which whoever
opens the pull request can edit: the placements and where each comes from, the
placements dropped, the planned pages linked and those left for an editor, the
pages released for a split, the notes, the sync's items for an editor and the
pages to check. The pages are the
sync's, made from docstrings that the Lean pull requests' reviews covered. For
each page under "Pages to check", the reviewer compares the page with its
declaration's new docstring, and opens a page-problem issue for one that no
longer matches: once the batch writes the new digest, no sync reports that page
again. Each planned page the batch links is compared with its declaration as any
linked page is ([Writing pages](#writing-pages)), starting with the kind the
page recorded and the declaration's own, which the description gives. A link to
a declaration that does not state the page is a finding: close the batch, and
before the next batch, fix `main` in a graph pull request: link the page to the
declaration that states it, or give the declaration its page, as the sync from
the batch's base writes it (above), so that it is no candidate any more. A link
to the declaration that states the page, whose page only needs restating to
match it (dropping a hypothesis the declaration does without, say), is no reason
to close the batch: open a page-problem issue for the page, as for a page to
check. For each page released for a split, the reviewer checks that the
declaration the release names as the one its split links the page to is the one
that split pull request's diff links it to, and that the diff credits none of
the declarations the release gives pages, as a split that writes their pages
itself would (by the graph pull request route above, say): otherwise one
declaration may be credited twice once the split merges. A release that does not
match is a finding: close the batch, and make it again with the release
corrected.

A batch is never updated but by a refresh, or by trailing merges of `main` as
below. When `verify`, run from an up-to-date `main`, fails, or when the merge
queue removes the batch, close it and make the next one from a fresh `main`:
the next batch starts where the last merged one ended, so a closed batch loses
nothing. Never merge `main` into a batch any other way: `verify` refuses
anything but one commit on the commit it names, or a refresh of it, and a
trailing merge is checked before it lands as its paragraph below says. If a
merged batch is reverted, make the next one with `--base` set to the reverted
batch's base.

**Refreshing a batch.** A batch writes thousands of lines of
`scripts/wiki-sync.json`, one a declaration, and of placements in
`scripts/taxonomy.json`, one a module, so a later pull request that writes a
digest or a placement beside one of them, which git cannot merge, makes the
batch conflict with `main`. `verify` then merges those files from the batch's
`Graph-sync-through:` commit, when they are the only files git cannot merge:
the digests key by key, the placements module by module, with the batch's own
placements written onto `main`'s file as `make` writes them. A digest or a
placement that one side adds, changes or removes is that side's, one both set
alike stays, and one they change differently, a removal against a change
included, stops it. When it passes,
`python3 scripts/graph_batch.py refresh <head>`, run
from an up-to-date checkout of `main`, commits a merge of `main` into the pull
request's head, the batch or its last refresh, whose tree is always the batch's
own merge into `main`, never the head's. It prints a description that names the
commit of `main` merged and every placement and digest taken from it, or, when
they are too many to list, their counts, and `--keys-file replies.md`
writes the comment that names their declarations, in parts of under 60,000
characters (`replies-2.md`
and on) when one is not enough. It refuses a head that merges cleanly, and a
head or a batch that git cannot merge into `main` in any other file; for a
refresh of a refresh, also a digest that the batch and `main` had changed alike
by the head's own refresh and that `main` changes after it, and a tree other
than the one the head's own merge into `main` gives: make a new batch then.
`verify` on the new head checks the batch as before, checks that each refresh
is exactly what `refresh` writes, tree and message, computed by the same
function, and runs the scoped check on the newest refresh, or on its merge into
a newer `main`. `verify <head> --refresh-of <batch>`, with the batch's full
commit name, checks only that much and that the batch is a batch of `main`,
skipping its recompute, and says the batch was not verified: a reviewer runs a
full `verify` of the batch once, then `--refresh-of` on each refreshed head,
which still needs a fresh approval at its push. A batch merged through such a refresh counts as merged. A merged
head whose message's first line is a refresh's subject, `Refresh the graph-sync
batch <12 hex> with main at <12 hex>`, but that fails that check stops `base`,
`make` and `verify`, naming its merge, wherever it lands after the last batch's
`Graph-sync-through:` commit. Once that merge is understood, a reviewed pull
request adds its full commit name, a space and the reason to the code-owned
`scripts/graph-batch-resolved.txt`, and the three pass over it, as the list on
the `main` being checked says; a malformed line there stops them too. Every git
command the tool runs reads git's own defaults for the settings that change a
merge or a checkout, and its merges take attributes from the tree alone. It
refuses to merge with a configured merge driver that a merge would use, and to
run at all when `$GIT_DIR/info/attributes` has a line that is neither blank
nor a comment, as git applies that file above the tree's own attributes, so a
runner's configuration does not change what it certifies. Verify from a clone
whose `info/attributes` has none, or comment its lines out. The tool needs git
2.43 or later, for the `--attr-source` its merges pass, and refuses an older
git first; a failure of git itself stops it as the runner's, never as a merged
claim's. **Publishing a
refresh:** its first parent is the pull request's current head, so pushing it
to the pull request's branch is a fast-forward that needs no force; its second
parent is the commit of `main` it merges, so the pull request, whose changes
GitHub shows from its merge base with `main`, shows only the batch's changes and
the regenerated digests. Push it as `refresh` wrote it: a refresh whose message
was edited is refused. The message carries none of the batch's trailers:
`verify` takes the releases and the hold list from the batch commit itself,
where the refresh's first-parent line starts, which no refresh changes. Its
author and committer are whoever runs `refresh`, as for `make`. The comment that
`--keys-file` writes goes with the push. The push dismisses the approvals: the
code owner approves the new head once its reviewer has run `verify` on it and
read the digests and placements taken from `main`.

**Trailing merges.** A batch's pull request may also trail `main`, brought up
to date by hand: each trailing merge merges a commit of `main`'s first-parent
history, later than the one before, into the pull request's head, the batch or
the trailing merge before, never a refresh. The first line of its message is
`Merge main at <12 hex> into the graph-sync batch <12 hex>`, the first digits
of that commit of `main` and of the batch, and its message ends with the batch
commit's `Graph-sync-` trailers, copied byte for byte, so that the batch still
ends at its own `Graph-sync-through:` commit. Every file git merges cleanly
stays exactly as git merges it, mode included. Only folder pages, links files,
`scripts/taxonomy.json` and `scripts/wiki-sync.json` may be resolved by hand,
each with its parents' mode, as the exact three-way merge of the two sides from
their merge base: the two JSON files byte for byte as `refresh` writes them,
the digests key by key and the placements placement by placement; the links
rows by article id, every raw line exactly as many times as the merge gives it,
in any order; and a folder page's entries, its non-blank lines, likewise
counted, as the merge base's, with what either side added and without what
either removed, in the order each side gives them. An article id, a key or an
entry that the two sides changed differently, or that one removed while the
other changed it, is a real conflict, which no trailing merge resolves. A
folder page whose entries one side reorders cannot keep both sides' orders, so
no trailing merge resolves it either: make a new batch then. A batch merged
through such a chain counts as merged: `base`, `make` and `verify` re-check each
trailing merge from git alone, and stop, naming its merge, on a merged head
whose first line is a trailing merge's subject but that fails that check, and
on one whose message carries `Graph-sync-` trailers but that is no batch,
refresh or trailing merge, until `scripts/graph-batch-resolved.txt` lists that
merge, as for a refresh. A batch's pull request lands with a merge commit, as
the merge queue lands it, never squashed or rebased: the tools read a pull
request's head as the second parent of the merge that landed it.

Before a trailing head lands, as batch 6's did, it gets the check `base` runs on
a landed chain, on its landing simulated: `git merge-tree --write-tree
origin/main <head>`, then `git commit-tree <tree> -p origin/main -p <head> -m
'Merge pull request #N from …'`, then `python3 scripts/graph_batch.py base <that
commit>`, which re-checks each trailing merge exactly three-way against its two
parents and must print the batch, not the one before it. `git merge-tree` must
merge cleanly (exit 0): if it does not, add a trailing merge of that `main` or
make a new batch. Re-run the check whenever `main` moves before the head lands.
A code owner then certifies the head before it lands. `verify` refuses a
trailing head, as it is no refresh, so an unchecked trailing head cannot pass as
one.

**Merged-PR lists.** `make` and `verify` find the pull requests a batch's range
merged, whose descriptions give `Place:` lines and `Graph:` claims, from the
merge queue's merges on `main`'s first-parent history, `Merge pull request #N
from …`. A `main` that merges some pull requests otherwise, as a squash of one
parent or within a merge of integrated trees, needs `--merged merged.json`
with both commands: a list of every pull request the range merged, each with
its number, its commit, whose change from its first parent is the pull
request's own, and its kind, oldest first, for the commit the batch is made
on. A `merge` is a merge queue's merge; a `fix-merge` is one whose second
parent is a review fix, a commit of one parent, the pull request's head, whose
message starts `review fixes applied by atlas reviewers:`, so that the merge
brings the pull request with the fix; a `squash` or a `fix-squash` is a commit
of one parent whose first line is `Squashes #N at <commit>`, or `Merge pull
request #N from …`, for its number. A pull request merged twice is listed
twice.
`python3 scripts/merged_list.py <base> <head>` writes the list from git's
history alone, so that a reviewer can regenerate it and compare: the merges and
squashes on the first-parent history, a `Merge branch …` merge giving nothing,
and for any other merge there, a merge of integrated trees, those on its second
parent's own first-parent line after its first parent, by the same rules; a
merge of trees on such a line, which `main`'s history since batch 1's base
(42d1c776) does not hold, stops it.
Both commands take the same entries from git and refuse a list that is not
exactly them, by number, commit and kind, a `fix-squash` standing for a squash
as git cannot tell the two apart; they also refuse one that names a commit
outside the range or twice, a `merge` or `fix-merge` that is not that pull
request's merge, a `fix-merge` whose second parent is no review fix, a squash
that is not that pull request's, or that lists a commit after one of its
descendants. `verify`
must be given the list `make` took, and both then read every description from
`--bodies`: it must give an entry for every pull request the range merged, and
the rendering (`html`) of every description it does not withhold. An entry
whose `author_route` marks its description withheld has an empty body, and
that pull request's `Place:` and `Graph:` lines count for nothing, which the
batch's notes say. A batch's own pull request lands as a plain merge queue's
merge whose second parent is its head, never as a fix-merge, a squash or within
a merge of trees: the tools take the second parents of those merges for the
heads that may be batches, and one landed otherwise is not seen.

### Mathlib-credited pages

A page may state a Mathlib declaration instead of an ATLAS one when the wiki
needs a result or concept that only Mathlib proves: for a card, as a
prerequisite a planned page lists, or as an entry of a reviewed mathgraph
manifest ([mathgraph-import.md](mathgraph-import.md)). Its annotation, in its
subject's links file like every other ([Placing pages](#placing-pages)), names
Mathlib's repository in its Lean link and says so in Autoform's extension:

```json
{"subject": [{"type": "generic", "uri": "../roadmap/<folder>/<page>.md"}], "id": "af_...",
 "object": [{"type": "lean", "uri": "https://github.com/leanprover-community/mathlib4",
             "location": {"declaration": "<Mathlib name>", "module": "<Mathlib module>"}}],
 "extensions": {"org.autoform": {"mathlib": true}}}
```

Autoform shows it as in Mathlib, and it is never a task ([What the tools
own](#what-the-tools-own)). Its page states what the declaration states
([Writing pages](#writing-pages)) and commits no dependency section ([What the
tools own](#what-the-tools-own)). The `mathlib` flag is what credits Mathlib: a
Mathlib link on a row without it is a reference, which leaves the page's own
declaration its credit. The build reads every row as Autoform does, over the
links folder's defaults: a link with no `uri` is a Lean link to this project,
and a link with a `uri` but no `type` is no Lean link at all. The defaults never
set `kind` or `status`, which the build derives for each page from the Lean (or,
for a page with no Lean link, as [Writing pages](#writing-pages) says). A
page's own declaration is its Lean link to this project with role `states`, or
its only such link when none has a role, never the first by position. A link of
another type (PDF, HTML, LaTeX, generic) is a reference, whatever its role; so
is a Lean link to another repository, but one with role `states`, like a link of
a type Autoform does not know with that role, says the page is stated elsewhere,
and the page then credits none of this project's declarations. A flagged row
names exactly one Mathlib declaration, in a Lean link to Mathlib's repository,
and none of this project. A row's subject names its whole page: a
percent-encoded spelling is the same page, while a subject with a query, a
fragment or a location names only part of one, and Autoform leaves such a row
out. A page has one row, a row names a page that exists, a folder page's row
credits nothing and has no `kind` or `status`, and a declaration has one page;
otherwise the build stops before writing anything. A row an earlier sync wrote with only a module and a
name counts as the one declaration the Lean index gives it, and as none when the
index gives none or several. The extraction, `lean-facts` and `declarations`
decide so, and stop when it and another page stand for one declaration, or when
the row also holds that declaration back; `lean-facts` then gives the build's row
that declaration's Lean link, which Autoform and the cards read as any other.

The build lists such declarations (`sync_wiki.py mathlib-names`, whose output
may not lie inside `blueprint/`), imports their
modules in the dependency dump, and records which of them each article and each
of them reaches, through the constants no page credits, the project's and
Mathlib's alike, by the rules of the [Source ownership](#source-ownership)
list: a statement through what those constants state, a proof through
everything they use, their types included. An article depends on such a
declaration only where its statement or its proof names it itself (a
definition's body and an inductive type's constructors count as its
statement): one it reaches only through other constants gives the page no edge
to it. `extract_v2_lean_dependencies.py --registry` writes that registry beside
an unchanged `build/lean-dependencies.json`, with the digest of the credited
names, of the rows' `duplicates` lists, of the dump and of that extraction,
Mathlib's revision, and a format of its own. `lean-facts` and the cards take the
registry only beside the extraction it was written with, and only for their
checkout's credited names and `duplicates` lists: a `duplicates` edit can change
the bridges and leave the extraction as it was. Like that extraction, it holds
only for the dump and the checkout it was made from, which they cannot check
otherwise, so the wiki job makes all three in one run. Before
it writes either file, the extractor
refuses a dump that is not in the current format, was made at another Mathlib,
is not one whole stream (its header first, its footer last, rows between), has a
row unlike those the dump writes, or does not answer exactly the listed names.
`lean-facts --registry` checks that the registry is
well formed, in the current format, and was made from the checkout's credited
names and `duplicates` lists at its Mathlib, that
its found and missing names split those names, that each of its edges joins a
declaration a page credits to one it found and none is both kept and left out,
and that a module a row names is the declaration's, before it writes anything;
with or without the registry, it also stops when the extraction has no row for a
declaration a page credits and the Lean sources declare, which means it was made
for another state of the wiki. It then gives each page its declaration's kind
and its dependencies on the other pages, as for an ATLAS page. As there, they
are dependencies among the wiki's pages: a page with none has no prerequisite
among them. A credited name the build does not find in a Mathlib module, or
that is a declaration of the project, unlinks the page with a warning, as a
removed ATLAS declaration does: its Lean link, kind, status and `mathlib` flag
go, so the page no longer shows as in Mathlib, and its other links stay; it then
takes only a kind its row records ([Writing pages](#writing-pages)). A row
that names no module is looked for only in the modules the build imports. A
Mathlib bump that moves a credited declaration to another module stops
`lean-facts`, which names the new module, until the row names it: the bump
updates the row in the same change.

### Pages imported from mathgraph

`scripts/import_mathgraph.py` adds pages adapted from mathgraph, Jack McCarthy's
graph of textbook results, from a manifest reviewed row by row
([mathgraph-import.md](mathgraph-import.md)): planned pages, and pages credited
to a Mathlib declaration ([Mathlib-credited pages](#mathlib-credited-pages)).
The annotation of such a page records its origin under `org.atlas-wiki` as
`"seed": {"source": "mathgraph", "node": "<node id>", "revision": "<commit>"}`.
A planned page also lists there each prerequisite not yet linked by the import,
in `"pending": [{"key": "<mathgraph key>", "kind": "statement" | "proof",
"reason": "<reason>"}]`; a pending entry does not imply that no page states it.
Such a planned page is then a [node still to expand](#nodes-still-to-expand): it
carries `not_ready`, and its `## Expansion` section names the prerequisites a
good expansion links. A Mathlib-credited page has no pending entries, no
`not_ready` and no `## Expansion`. The importer never edits a page it imported
again. An editor who links a prerequisite under `## Depends on` or
`## Proof depends on` removes its entry in the same change, and `## Expansion`
and `not_ready` with the last one; no tool makes or checks that edit. After the
import a page is edited like any other; `scripts/mathgraph-map.jsonl` keeps the
digests of mathgraph's text, so that a later release can tell what a later
mathgraph revision changed.

## Page chrome

GitHub Pages publishes a site of at most 1 GB, so the theme's share of each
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
([cards.md](cards.md#reading)), with
`website/theme/stylesheets/atlas-cards.css`.

## GitHub Actions and publication

`Blueprint Pages` builds the site from `main` at 03:17, 09:17, 15:17 and
21:17 UTC and on manual runs (**Actions → Blueprint Pages → Run workflow**). It
starts on every PR too, but its first job, `decide whether to build`, lets the
build run only when the PR's merge commit changes, compared with its first
parent, what builds and checks the site: the scripts its jobs run and their
tests, `scripts/check_public_references.py`, which the importer imports, the
site configuration (`website/`), the documents the build
reads (`docs/mathgraph-import.md`, whose JSON schemas a test of the importer
compares with the importer's, and `docs/mathlib-layer.md`, which the Mathlib
layer job copies into its artifact), the workflows, which its tests read,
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
when the PR changes the wiki (`blueprint/`, but modules' sidecars), whose pages,
annotations and site inputs it builds and checks, or one of the two ledgers its
checks compare with the PR's base commit, the import map
`scripts/mathgraph-map.jsonl` ([The map](mathgraph-import.md#the-map)) and the
card move ledger, `scripts/card-moves.jsonl` and the fragments of
`scripts/card-moves.d/` ([Move ledger](cards.md#move-ledger)). Only a PR's
build checks the wiki's moves and card retirements since that base against the
move ledger, and fails on a Mathlib source link that disagrees with its title:
`main`'s runs have no base commit and report such a link without failing
([mathlib-pages.md](mathlib-pages.md)). The job reads the PR's whole diff: a
`paths` filter would be matched against its first 300 changed files only, so a
PR with more changed files outside the list, Lean files say, could hide a listed
file after them. On any other PR, the build's jobs are skipped and
`test the site scripts` runs the build's unit tests alone, in a few minutes, so
that PRs that change only Lean library files, `scripts/taxonomy.json`,
`scripts/wiki-sync.json` or modules' sidecars (`blueprint/modules/`) do not
wait about 50 minutes for the build, while the tests that read such files still
run: some check the committed taxonomy as the
wiki, the Mathlib layer's strict join and the Mathlib pages read it. A PR that
changes only Lean library files those tests do not read, provenance and
documentation skips them too: `scripts/ci_scope.py` lists the four Lean modules
and the document the tests read besides the graph's data and their own code.
`lean-facts` turns a renamed or deleted declaration into an unlinked page rather
than a failure, CI's `check the graph` checks the graph as committed and, on
every PR and merge group, the move ledger's integrity
([Move ledger](cards.md#move-ledger)), `Graph sync` checks every PR's
declarations, and `main`'s scheduled build checks the whole wiki, its site and its
cards as they stand, a failure there being fixed on `main`. The ledger step,
`scripts/card_moves.py check --base` against the commit the merge commit or
group was made from, is there because fragments, with distinct names, merge
without the shared end-of-file conflict of one file, so that only this step
sees them together before they merge. It reads the ledger's files and Git
tree-entry metadata (names, modes and types) for regular roadmap `README.md`
files, not page contents, and nothing else: it fails on rows that break a rule
among them, an edited frozen file, an edited merged fragment or new fragments
that interact. Whether each move ends at a live page of its article is the wiki
job's ledger step's (`scripts/cards.py moves`), and whether every move since the
base has its row stays `check the cards`'s; neither gates a merge. A push to
main checks the combined ledger alone.
With write access, build and check a branch before it merges with
`gh workflow run blueprint-pages.yml --ref <branch>`, or pick the branch under
**Run workflow**: the run builds the branch as a run of `main` does, without a
base commit, but skips what only publication needs (packing the wiki job's
site for GitHub Pages, keeping the full site, the Pages uploads and the
deployments, below). Merge groups do not run the workflow at all: it is not a
required check, so a merge-group run could not stop a merge, and CI's required
build already imports every v2 module together
(`scripts/check_declaration_collisions.sh`). Do not make `build the wiki` a
required status check: merge groups never report it, so a required check would
hold every merge group until the queue's timeout removed it. Its unique
`build the wiki` check must succeed before deployment. Tests, Lean compilation,
dependency extraction, rendering,
and strict site checks run in one read-only job from one checkout. The job
restores the builds CI saves from `main`, under CI's keys: the `lake-build-*`
build of the commit a PR is tested against, else `main`'s newest, and the
`lake-deps-*` package builds. It saves no cache of its own. The Mathlib
layer is built beside it, from the same builds, in a second read-only job,
`build the Mathlib layer`,
the Mathlib pages in a third, `build the Mathlib pages`, and the card scripts are
tested and the cards checked in a fourth, `check the cards`, from the wiki job's
dependency artifact ([cards.md](cards.md#checks-and-ci)); deployment waits for
none of them: it publishes the wiki job's site, packed for GitHub Pages like
the full site. Once it has, and if the Mathlib pages job succeeded, `publish
the full site` publishes that job's full site, packed for GitHub Pages ([The
GitHub Pages copy](#the-github-pages-copy)). Before either site is uploaded,
`scripts/pages_size.sh` measures it as the upload packs it and refuses an
archive over 950 MB, 5% below 10^9 bytes, since GitHub Pages publishes sites of
up to 1 GB. The wiki job checks the move ledger its site serves and derives the
card data its site shows itself, after `lean-facts` and before rendering, in two
steps that fail closed: a card error leaves the site without cards but with its
moved addresses, and fails `check the cards` only; an invalid ledger leaves it
without either ([cards.md](cards.md#reading)). The only write-capable jobs are the two Pages
deployment jobs; they run no Lean or Python package code. Each first reads the
commit of the site GitHub Pages serves, from its newest successful deployment,
and publishes only if it is the run's commit or one of its ancestors;
otherwise, or if that commit cannot be read, the job fails and publishes
nothing. A re-run, after "Re-run failed jobs" say, therefore never takes the
site back to an earlier commit. Runs from before this check have no such guard:
do not re-run their deployment.

`Graph sync` runs on every PR, Lean-only ones included, and on every merge
group. Its `graph sync` job checks out the PR merged into its base, installs
Autoform at `.github/autoform-ref` as the wiki job does, and runs the scoped
check of [Maintaining articles](#maintaining-articles) against the merge
commit's first parent, or the queue's base on a merge group. It reads the Lean
sources only, with no Lean build, and takes a few minutes. It only reports for
now: the check's step cannot fail the job, which is not a required check. The
verdict, the command that fixes it and whether the PR's wiki changes are only
the sync's go to the job summary and the `graph-sync` artifact. A PR that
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
successful build keeps the built site for a day as the `blueprint-site`
artifact, which `build the Mathlib pages` reads; `main`'s can be downloaded or
mirrored. Successful `main` builds also keep the site with its Mathlib pages
for three days as the `blueprint-site-full` artifact, unpacked, for hosting
elsewhere. No repository setting is changed merely by adding this workflow.

### The GitHub Pages copy

GitHub Pages publishes sites of up to 1 GB. It compresses the files it sends
but counts the files it stores, and it serves a stored `.gz` file as
`application/gzip`, without `Content-Encoding`, so the browser leaves it
compressed. Its copies of the wiki job's site and of the full site therefore
store each page under `mathlib/` and `roadmap/` gzipped, in a bundle of its
folder, `packed-N.bin`: the folder's pages one gzip member after another, in
the order of their paths, a new bundle starting where the next page would take
one past 1 MiB. The Pages archive gives each file a 512-byte header and pads it
to a whole block, so one bundle a folder saves both on every page. At the
page's address, a small page with the same title names the page's bundle, where
its member starts, its length and its last 8 bytes, the gzip trailer that holds
the page's CRC-32 and length, and loads `javascripts/pages-packing.js`
(`scripts/pages_packing.js`) as `pages-packing.js?v=3`, a version bumped
whenever the small page's format or the files the script answers with change,
so that a new copy never runs an older cached script. The script fetches the
member, asking for its bytes alone by range and cutting it from the whole
bundle when the server sends that, checks that it is a gzip member with that
trailer, inflates it with `DecompressionStream` and opens it in place of the
small page, at the same address and anchor. GitHub Pages lets browsers keep a
page for 10 minutes, so after a deploy a cached small page may name a place
that the new bundle gives another page, or a cached bundle may hold another
page where a new small page points: when the member does not check, or cannot
be fetched or inflated, the script fetches the small page once more, past the
cache, and the member it names then, past the cache too, or says why; it never
opens another page. It also opens a small page of a copy made before bundles,
which names its page's own `PAGE.gz` in its folder. The explorer and the
project map fetch the pages they show: the script answers their fetch of a
stored page with the inflated page, which it finds from the small page at the
page's address in the same way, so the other pages that run either, the home
page, `coverage/index.html`, the standalone map `dependencies/map/index.html`
and the pages under `sources/`, load it first in their head, by the same
versioned address. The project map's data under `dependencies/map/data/`, its
parts, `search.json` and `relations.json`, and the explorer's scope and chapter
data under `dependencies/scopes/` and `dependencies/chapters/` are stored
gzipped too, as `FILE.gz` with nothing at their address: only the map and the
explorer fetch them, and the script answers those fetches with the inflated
file. In the copy's catalog, `dependencies/index.json`, each `data_url` that
names such a file names its stored copy, `FILE.gz`, which the script answers
the same way, and `dependencies/wiki-links.json` gives that catalog's SHA-256
as `index_sha256`, as the explorer requires. The catalog is stored gzipped too,
as `dependencies/index.json.gz`: the script answers the explorer's fetch of
`dependencies/index.json` with it, inflated, so the explorer hashes those
bytes, and the pages' links that download the catalog name
`dependencies/index.json.gz`, which the browser saves gzipped. Its own address
holds only a short note that names `index.json.gz`, so that a reader or a tool
that asks there learns where the catalog is, and an explorer run by an older
copy of the script, which fetches that address itself, finds no catalog and
says so. Where the copy has no `dependencies/index.json.gz`, as a copy made
before it was stored so, the script reads the catalog at its own address
instead. The `blueprint-site` and `blueprint-site-full` artifacts keep the
catalog, the wiki layer and the pages as built. Autoform's manifest of the
render, `publication.json`, which nothing in the site reads, is stored the same
way, as `publication.json.gz` with nothing at its address: on GitHub Pages it
is published at `publication.json.gz`, not at `publication.json`, while the
`blueprint-site` and `blueprint-site-full` artifacts keep it plain. The map's
`index.json` and every other file are published as built: the pages that run
the explorer preload the map's `index.json`, and tools outside the site read
`tasks.json`.

```sh
python scripts/pack_pages_site.py pack site-full site-pages
python scripts/pack_pages_site.py check site-full site-pages
```

`pack` writes the GitHub Pages copy. `check` requires every file of the site to
come back from it byte for byte, as its copy, by inflating its stored copy or
its member of its folder's bundle, by removing the script tag `pack` added or
by undoing the changes to `data_url`, to `index_sha256` and to the links to the
catalog above, each small page to be the one `pack` writes and to name its
page's member, with its trailer, where `pack` puts it, each member to be
exactly the one `pack` writes and to inflate to the page, each bundle to hold
its members and nothing else, each stored data file, the catalog and
`publication.json` to have no plain copy and no page to link to, preload or
load it, the catalog's address to hold the note, each `data_url` that names a
stored data file to name its stored copy, and the copy to have no other file.
The wiki job packs and checks its site before uploading it; the Mathlib pages
job does the same with the full site, on pull requests too. On the full site of
27 November 2026 (39,342 files, 3,044,837,982 bytes), the 20,215 pages under
`mathlib/` and `roadmap/` go from 2,449,502,501 bytes to 297,650,911 bytes with
their small pages, and the map's 258 data files from 356,448,636 bytes to
30,076,853 bytes: a copy of 566,619,937 bytes in 59,558 files, whose Pages
archive has 635,176,960 bytes, against 961,556,480 bytes with the pages alone
stored gzipped. The wiki job's site of that day (28,954 files, 1,705,855,924
bytes) packs into 423,294,011 bytes, a Pages archive of 472,862,720 bytes.

On GitHub Pages, these pages and the map need JavaScript and a browser with
`DecompressionStream`, which every major browser has had since 2023, to open.
Without them, and for search engines that do not run JavaScript, a page is the
small page, whose note, shown after two seconds, says that it is stored
compressed (the small page usually fits in one 512-byte block of the
archive); the theme's layout for readers without JavaScript (see
[Page chrome](#page-chrome)) remains in the full site, which stays the
`blueprint-site-full` artifact.
