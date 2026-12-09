# Graph rules

The graph covers the maintained v2 libraries: `MathlibExt`, `CSLibExt`,
`PhyslibExt`, `Domains` and `WantedExt`. The archived `v1/` package is outside
it.

This page is for authors and reviewers: what the graph is made of, what a pull
request may change in it, and how to move a page or expand a node.
[Maintaining the graph](maintaining.md) is for maintainers, and
[The website](../infra/website.md) says how the website is built.

These rules apply to any PR that changes the graph: `blueprint/roadmap/`,
`blueprint/links/`, `blueprint/atlas.json`, `blueprint/coverage/`,
`scripts/taxonomy.json`, `scripts/wiki-sync.json`, `scripts/card-moves.jsonl`,
`scripts/card-moves.d/` or `scripts/mathgraph-map.jsonl`. They add only what
ATLAS needs to AutoformBot's [blueprint
format](https://github.com/facebookresearch/autoform-bot/blob/b1fe52ba726bb675d9c974203fce427fe4927ff9/autoform_cli/reference/blueprint-format.md),
at the commit in `.github/autoform-ref`; where ATLAS needs something the format
lacks, open an AutoformBot issue rather than diverge.

The rules are normative: every graph PR is held against them, by its author
and by its reviewers
([Wiki and graph PRs](../contributing/reviewing.md#wiki-and-graph-prs)).
[Writing pages](#writing-pages),
[Nodes still to expand](#nodes-still-to-expand),
[Placing pages](#placing-pages) and [Cards](#cards) need a reader's judgment.
[What the tools own](#what-the-tools-own) is the mechanical layer, and
[Procedures](#procedures) gives the steps. How to open a graph PR is in
[Graph PRs](../contributing/working.md#graph-prs).

## Source ownership

- `blueprint/roadmap/`: committed mathematical pages and reading order.
- `blueprint/links/`: literature-links annotations associating pages with
  Lean declarations, stable article IDs, and navigation metadata.
- `scripts/taxonomy.json` and `blueprint/atlas.json`: subject organization.
- Card records in `blueprint/links/`, and the move ledger,
  `scripts/card-moves.jsonl` and the fragments of `scripts/card-moves.d/`: the
  cards readers navigate by, and the addresses moves retire
  ([cards.md](cards.md)).
- `scripts/mathgraph-map.jsonl`: the mathgraph results imported and the page
  each was written at ([mathgraph-import.md](../mathgraph-import.md#the-map)).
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

The website's HTML, the compiled dependency dump, `site-src/` and `site/` are
build outputs, not committed sources. `blueprint/migrations/` remains the
existing migration ledger and is left out of the website.

The pages keep their edited prose: they do not assert that every page matches
the latest Lean statement. Declaration and docstring changes should be reviewed
with the sync's report ([Maintaining the graph](maintaining.md)).

## Writing pages

- **State what the declaration states.** Give every hypothesis and convention
  that changes the meaning (`x / 0 = 0`, truncated subtraction, a `[NeZero q]`
  argument, a list's default entry). A fix to a statement also goes into the
  Lean docstring on `main`, in the same PR or a linked issue, since the sync
  reports drift only one way. When the declaration is false, vacuous,
  unsatisfiable, mis-specified or private, the page states the source's
  mathematics and holds the declaration back, as
  [Maintaining the graph](maintaining.md) describes.
- **Keep a linked page to its declaration.** A linked page's statement states
  exactly what its declaration states, and a page links a declaration only when
  the declaration states the page's main result: never move a main result into
  the Remarks to fit a link; leave the page planned, or unlink it ([Maintaining
  the graph](maintaining.md)). What the page's sources claim beyond it stays on
  the page, in a paragraph under `## Remarks` that opens "The source's claims
  beyond the statement above." The paragraph only quotes: each claim verbatim
  and credited to its source with a locator, and, when no source that makes it
  settles it (Rest on settled sources, below), followed by a note saying so,
  such as "The source is an unrefereed preprint."; it states nothing of the
  page's own and is no `## Expansion`. Where another page states a claim through
  its own declaration, link that page rather than quoting the claim. Any other
  clause, one that the declaration does not state and no source claims, such as
  a derivation or a counterexample, goes in the issue or pull request
  description, not on the page. This holds for a statement a pull request writes
  or changes; it does not sweep pages already on `main`. A page the sync writes
  takes its declaration's docstring as its statement, so such a docstring makes
  no mathematical claim beyond its declaration either. A Lean pull request that
  restates a linked declaration fixes its page so ([Say how a pull request
  touches the
  graph](../contributing/working.md#say-how-a-pull-request-touches-the-graph)).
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
  version settles what it specifies. A complete, checked Lean proof settles what
  it proves, refereed or not: it has no `sorry` and uses no axioms beyond the
  standard `propext`, `Classical.choice` and `Quot.sound`. For a proof in this
  repository, that check is the axiom check of the required build; a proof
  elsewhere counts only when it is in a public library cited at a fixed version,
  with a documented check, a comparator or kernel check, that the proof proves a
  named Lean statement, such as Mathlib's `RiemannHypothesis`. Either way, such
  a proof settles exactly the statement it proves: when its Lean form is
  narrower than the page's statement, such as a special case or a restricted
  class, the page says that the statement is solved in that form only, and a
  refutation likewise settles only the form it refutes; when that form is a
  special case of the page's statement, the statement's refutation is a
  consequence (below). When the Lean statement proved differs in form from the
  page's statement or from the library's Lean statement of it, such as a
  `WantedExt` target against Mathlib's `RiemannHypothesis`, the page says which
  statement was proved, unless the two are shown equivalent in Lean or by a
  settling source. A page never says that Lean proves more than it does: it
  names exactly what the linked declarations prove. A paper accepted but not yet
  published settles what it proves when its acceptance is public, stated and
  dated: the authors' statement in the arXiv listing cited at a fixed version,
  or the journal's own list of accepted papers. The page then says so, as in
  `The arXiv listing states the paper was accepted to <journal> (arXiv:<id>v<k>,
  listing read <date>).`, or names the journal's list and the date it was read;
  it never calls the paper published and takes no preprint note. A consequence
  settled through such a paper may take a dated status line (below), which cites
  the source of the implication with its locator, and never says that this
  library proves it unless a linked declaration does. Other unrefereed work (a
  preprint, report, draft, manuscript, submission under review, online answer,
  blog post or talk), an open wiki such as Wikipedia or nLab, and a problem list
  such as the Kourovka Notebook settle nothing, at any version, though a page
  may cite them beside a settling source; no other source settles a statement
  either. A consequence of a settled statement is settled only by a source that
  settles the implication, as above, or by a complete, checked Lean proof of its
  own. One exception: a page that states a conjecture or open question as such
  is settled by the source that poses it, a problem list included; a page that
  states its resolution needs a source that settles the resolution. A status
  line on a page is dated, says how the result is known and cites its sources at
  fixed versions, so it stays true as the library changes (Prose is timeless); a
  quote that calls a question open may stay as dated history, and so may a
  neutral title. Leave a new planned page whose statement is not settled out of
  the pull request until it is; the pull request that later adds it cites the
  settling sources. Any clause whose mathematics a pull request adds or changes
  on a planned page rests on a settling source; leave out any that none
  supports. This rule does not sweep pages already on `main`: a clause whose
  mathematics a pull request leaves as it is stays, even if its wording is
  fixed, and so does the restatement that the pull request needs in order to
  hold a declaration back (State what the declaration states) or to unlink a
  page whose declaration was removed with no successor ([Maintaining the
  graph](maintaining.md)). Any other clause that the pull request adds or
  changes on a page already on `main` rests on a settling source. A reviewer may
  open a page-problem issue for an unsettled clause in either. A pull request
  already approved is not reopened for a status update: the update to its pages
  comes in a follow-up pull request. The rule covers statement pages with no
  Lean link, held pages included; folder pages are outside it, and a card's
  folder page follows [cards.md](cards.md).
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
  the page ([Maintaining the graph](maintaining.md)).
- **Prose is timeless.** Don't describe the library's state ("the Lean proof",
  "not formalized yet"): it goes stale as the Lean changes, and the website
  shows status already. A dated status line that says how a result is known,
  with its sources at fixed versions (Rest on settled sources), is not such
  prose.
- **`## Informally uses` records the source's proof, not readiness.** It lists
  only results the cited proof uses but the Lean need not; what the statement
  needs goes in the prose, and one the Lean also uses is redundant, not a
  finding. It links an existing page, never the page itself, closes no cycle,
  and never counts toward readiness.

## Nodes still to expand

- **Mark a node still to break down `not_ready`.** It is a planned page,
  not a folder page, whose annotation carries
  `"extensions": {"org.autoform": {"not_ready": true}}`. Its page says what
  the node covers, which sources it follows, and what a good expansion
  contains. Autoform never lists it as a task to state or prove, and counts
  it in its scope's status, so a folder still to expand does not look
  finished. Breaking it down is a graph task
  ([Graph tasks](../contributing/picking-work.md#graph-tasks)).
- **An expansion replaces the node** with pages beside it that together cover
  its mathematics at a sensible granularity, deletes the node's page and
  annotation (its `id` is never reused) and records its retirement in the move
  ledger, and repoints every link to it. A new
  page that is still high-level is a new marked node. Follow
  [Expanding a node](#expanding-a-node), which says when a new page may
  become a wanted statement.

## Placing pages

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
  The lists are the website's navigation and reading order: an unlisted
  statement appears only under "Other statements", and an unlisted planned
  page or subfolder does not appear in its chapter at all.
- **Each page has one annotation,** in `blueprint/links/<Subject>.jsonl`
  (`roadmap.jsonl` for the root page), naming at most one Lean declaration;
  otherwise Autoform's status for it is ambiguous. `autoform links set` does
  not write these per-subject files.
- **Moving a module or folder changes `scripts/taxonomy.json` in the same PR,**
  or the next sync and the next generated layout follow the old place. See
  [Moving a page](#moving-a-page). Moving pages into a card inside their topic
  is not a taxonomy change; it is recorded in the move ledger ([Cards](#cards)).
  A Lean pull request that moves a module's declarations to a new module leaves
  this to the next [graph-sync batch](maintaining.md#graph-sync-batches), which
  gives the new module their place when they keep their names.

## Library navigation

The roadmap root also has `Domains`, `CSLibExt`, and `PhyslibExt` entry points.
They link to the authored `## Library navigation` section at the end of
`blueprint/coverage/README.md`, whose links lead to canonical roadmap pages.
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

## Cards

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
  `python scripts/card_moves.py new-moves <slug>` starts; one fragment holds a
  PR's rows, in the order they happened, and a page gets an `id` before it
  moves; so does the retirement of a card or of a statement page, with what
  replaces it. Never edit `scripts/card-moves.jsonl`, which is frozen, or a
  merged fragment ([cards.md](cards.md#move-ledger)). `scripts/cards.py check`
  must pass.
- **A planned page may record its counterparts,** the Mathlib or ATLAS
  declarations that state its result or a close form, with how each compares
  ([cards.md](cards.md#counterparts)). Each is verified clause by clause against
  its declaration before it is written; it is data only, and gives no credit,
  makes no edge and never changes readiness.

## What the tools own

The tools write these, so they are never edited or committed by hand:

- `## Depends on` and `## Proof depends on` on a page linked to a declaration,
  of ATLAS or of Mathlib (an annotation with an `object`, or the module and name
  an earlier sync wrote): `sync_wiki.py lean-facts` writes them from the
  compiled Lean, those between ATLAS and Mathlib-credited pages from the Mathlib
  registry ([Mathlib-credited pages](maintaining.md#mathlib-credited-pages)).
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

`lean-facts` runs only on a clean checkout: it refuses when `blueprint/` differs
from HEAD (a file changed, staged, deleted or untracked there), its own output
of an earlier run included, so that every run derives its writes from the
authored rows and pages. Run the build's steps in a fresh, disposable checkout
or worktree, as the `build the wiki` job does, after saving or stashing your own
work. Only in a disposable checkout, and after reviewing any untracked files
there, restore `blueprint/` with
`git restore --source=HEAD --staged --worktree -- blueprint` (or
`git checkout HEAD -- blueprint`), also after a run that failed part-way.
`declarations` and `ids`, which write committed rows, refuse rows that carry
`kind` or `status` (a check of those two fields, not of every edit lean-facts
makes), and the scripts' tests fail on a committed row that carries them.
- `scripts/wiki-sync.json` and `blueprint/atlas.json`, which change only as
  [Maintaining the graph](maintaining.md) describes.
- `scripts/mathgraph-map.jsonl`, to which `import_mathgraph.py` appends a line
  for each page it imports
  ([mathgraph-import.md](../mathgraph-import.md#the-map)).

Each annotation has an `id` (`af_` and 24 hex digits) that is unique and never
changes; `autoform work` refuses an unfinished formalizable leaf without one,
so one such row stops the task list. `sync_wiki.py declarations` gives each row
it adds an `id`, and `sync_wiki.py ids` gives one to every row that has none,
such as a row written by hand; the scripts' tests fail on a row without one.

CI's required `check the graph` job runs `autoform check blueprint` on the
committed graph, which fails on cycles, dangling dependency targets and missing
declarations. Nothing runs `autoform audit` in CI; authors may run
`autoform audit blueprint --lean-root .`, and reviewers still check what it
reports, such as overfull folders (`overfull-container`) and two pages for one
declaration (`duplicate-lean-target`). `autoform work` lists the tasks once
`lean-facts` has run. The `build the wiki` job writes that list, with the commit
and the Autoform pin, to `tasks.json`: the website publishes it after each
`main` build, at <https://facebookresearch.github.io/atlas-lean/tasks.json>, and
every run of that job keeps it as the `tasks` artifact. [Picking a
task](../contributing/picking-work.md#picking-a-task) says how to pick one.

## Procedures

### Moving a page

Move it with `autoform move`, which rewrites the links. In the same PR, change
`scripts/taxonomy.json` when the move changes where the taxonomy places the
module or folder, list the page on its new folder page, and, across subjects,
move its annotation to the new subject's links file, which `autoform move` does
not do. A move into a card inside the page's topic leaves the taxonomy as it is;
record it in the PR's fragment of the move ledger instead ([Cards](#cards)). A
folder that a placement names with `"folder"` keeps its name: a PR that moves,
renames or deletes it changes that key in the same PR, as the sync and the
batch stop on a named folder that is not there, and a test checks it.

To regroup an overfull folder, `scripts/regroup_folder.py` takes these steps for
a whole group of entries: `nest FOLDER ENTRY... --title TITLE` moves the entries
named into a new folder below FOLDER, `parts FOLDER` splits all its entries into
`part-NN/` folders as `generate_wiki.py` lays out parts, and `by-module FOLDER`
gives each Lean module with two or more of a topic folder's pages a folder of
its own, counting only pages that credit a declaration Autoform's index
resolves. It moves each entry with `autoform move`, writes the new folder pages
and their rows, lists the moved entries on the new page in the order FOLDER
listed them, adds a row to the move ledger for every page and folder that moves,
makes a folder nested in a field or a subfield a subfield in
`scripts/taxonomy.json` and moves the placements of the topics it takes there
(it refuses a nest that would leave a page of a moved placement behind), then
runs `card_moves.py check` and `autoform check`. `--base` (`origin/main` by
default) must be in the branch: merge it first. A run writes its own fragment;
to add to one, name it with `--fragment NAME`, never one that a remote's main
branch (`origin/main`, a fork's `upstream/main`) has. One fragment holds a PR's
rows, so a second run in a PR refuses without `--fragment`, pushed or not. A
remote without a main branch makes appending refuse. It refuses while a merge,
cherry-pick, revert or rebase is in progress (finish or abort it first), and one
started during a run is not supported. `--dry-run` prints the moves and the
ledger rows and writes nothing. An apply stopped part way, by an error, Ctrl-C,
SIGTERM or SIGHUP (unless ignored, as under `nohup`), puts back what it wrote,
except files someone else changed meanwhile, which it leaves and names;
`kill -9` or a crash is not rolled back. A final check that fails leaves the
regroup in place for inspection. What to group and the new folder's title stay
the editor's choice.

### Expanding a node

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
