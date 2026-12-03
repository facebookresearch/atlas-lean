# Mathlib pages

The full site, which the workflow keeps as the `blueprint-site-full` artifact
for hosting outside GitHub Pages, has a page for every Mathlib module of the
graph's Mathlib layer ([`mathlib-layer.md`](mathlib-layer.md)), grouped by the
topics of `scripts/taxonomy.json`, and links the ATLAS statements to the
Mathlib declarations they use. `scripts/build_mathlib_pages.py` writes it from
the built site and the layer's `mathlib-graph` artifact of the same revision.
Like the layer, these pages are build outputs and are never committed: they
are about 1 GB of generated HTML. GitHub Pages, which publishes sites of up to
1 GB, gets the full site with its pages and the project map's data stored
gzipped ([BLUEPRINT.md](BLUEPRINT.md#the-github-pages-copy)).

## What a page shows

Each declaration of a module gets one block, in source order: its kind, its
name, a link to its source line at the pinned Mathlib revision, its signature,
its docstring, the declarations its statement uses and those its proof uses,
the declarations that use it, the ATLAS articles that use it (the layer's
bridge edges), and the ATLAS article that restates it, if one credits it with
`mathlib: true`. Uses are the layer's edges. As a display choice, used
instances are listed by name without links, after the other uses; instances
are nodes like any other and have their own blocks. The declarations and
articles that use a declaration are counted by whether they use it in their
statement or only in their proof, and up to 20 of each list are shown. A
declaration that a build has no page for is still named, and its name links to
its pinned source line.

Docstrings are rendered as Markdown with code blocks and the site's formulas,
without raw HTML, and keep only `http`, `https` and `mailto` links; a name in
code that is a declaration with a page links to it.

Pages, by site path:

| Path | Page |
|---|---|
| `mathlib/index.html` | the Mathlib pages' home: subjects with their counts |
| `mathlib/<Subject>/[<field>/[<subfield>/]]index.html` | a subject, field or subfield of the taxonomy |
| `mathlib/<Subject>/<field>/[<subfield>/]<topic>/index.html` | a topic with several modules |
| `mathlib/<Module>.html` | a module, named without its `Mathlib.` prefix (`mathlib/Topology.Basic.html`) |
| `mathlib/outside/index.html` | the modules that `mathlib_exclusions` keeps out of the taxonomy |
| `mathlib/<route>/index.html` | a notice where an index page moved away ([Moved index pages](#moved-index-pages)) |

A topic with one module has no page of its own: the module's page carries the
topic's title. A topic or folder that also has an ATLAS folder page links to
it. A declaration's anchor is its exact name (`#Finset.sum_comm`),
percent-encoded in links; every other `id` on these pages starts with `_`,
which no declaration's name does.

One page per module keeps a declaration's address independent of the taxonomy
and the number of files within hosting limits. Measured on the layer of
21 November 2026 (306,596 declarations): a page per declaration would need
306,596 files and about 3.4 GB of page chrome alone; a page per topic gives
4,105 pages and 1.45 GB of content, because every link carries a longer page
name; a page per module gives 7,970 module pages and 10,292 pages in all,
1.07 GB.

## Linking to a Mathlib declaration

A Mathlib declaration is identified by the pinned Mathlib revision and its
exact name: the `name` of a row of the layer's `nodes.jsonl.gz`. Data that
names one stores the name in a field named `mathlib` and the revision in
`mathlib_rev`; there is no other identifier, and no URL is stored.

Article prose links to a declaration's source line at the pinned revision, with
its exact name as the link's title:

```markdown
[double sums](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/BigOperators/Group/Finset/Sigma.lean#L120 "Finset.sum_comm")
```

`python scripts/mathlib_link.py GRAPH NAME...` prints such links from the
`mathlib-graph` artifact and refuses a name that is not a node. The address
works on every site, with or without Mathlib pages. Do not link with a custom
`mathlib:` scheme, which Autoform refuses to publish, or with the Mathlib
documentation's lookup address, which fails for declarations renamed upstream
since the pin.

## What the build changes in the ATLAS pages

- A link whose title is a declaration and whose address is written exactly as
  that declaration's source line at the pinned revision points to its Mathlib
  page. One that disagrees with its title is reported and left as written;
  `--strict-links`, as a pull request's build runs it, fails the build on it.
  A pull request builds the site when it changes the wiki, among others
  ([GitHub Actions and publication](BLUEPRINT.md#github-actions-and-publication)).
- The links that Autoform's Lean code blocks make to Mathlib's documentation
  point to the Mathlib page when they name a declaration that has one, and stay
  as written otherwise. Links to the documentation elsewhere are left alone.
- A statement box whose article credits a Mathlib declaration (status
  `mathlib`) links the credited name to its page; a credited name that is not a
  node is reported.
- A statement box lists the Mathlib declarations its Lean statement and proof
  use, up to 40 of each with their count, instances aside, in its dependency
  details.
- The home page links to the Mathlib pages, and the search index gets one entry
  per Mathlib page.

Everything about ATLAS that the build shows comes from the built site itself.
An article counts only where the site publishes it: its catalog entry
(`dependencies/index.json`) must lead to a page that has exactly one statement
box with the article's id whose heading carries the entry's anchor, or, for an
article that is its own page, to that page. Its title, address and Lean names
come from that entry; nothing is read from the blueprint sources, so an article
the site does not publish is never named, credited or counted.

`check` restores each changed ATLAS page from the built one, by removing what
the build added and putting back the links it changed, and requires the
original bytes. Every link of the Mathlib pages and every link the build added
or changed must lead to an existing file and anchor, and a link named after a
declaration to that declaration's anchor; every new search entry must name a
page.

## Moved index pages

Module pages and their anchors never move. Index pages do, when the taxonomy
changes: the root (route `""`), a scope's group page when the scope has a
module, at its scope path, and a topic's page when the topic has at least two
modules, at `<to>/<slugify(title)>`. A route is local to `mathlib/`, and
`mathlib/<route>/` and `mathlib/<route>/index.html` serve the same page or
notice; `outside` is never a route. The record in `scripts/mathlib-moves.d/`
says where some index pages went, and the full site keeps a notice at the route
of each verified row (below) that no page holds. The record is small and
reviewed, and its completeness is advisory: a move without a row gets no
notice. Until a required check verifies each row where it merges, no row is
added and the record stays empty ([Limits](#limits)).

### The record

Each change adds one fragment, `<YYYYMMDDTHHMMSSZ>-<slug>.jsonl`, named and
read as the card move ledger's fragments are
([cards.md](cards.md#move-ledger)): a published fragment is never edited,
renamed or deleted, and a new one is stamped no later than an hour past the
check's clock. Every entry the folder has on `main` stays as it is, by its
mode, type and Git object id, whatever it holds, and no path is used twice: a
new fragment is a path `main`'s first-parent chain never had, by any kind of
entry (a file, a folder, a link, a submodule), even one removed since, and an
entry that holds no fragment, empty or malformed, is never filled in. A check
of the working tree takes an entry as Git's index has it unless the working
tree changes it, so a submodule a clone leaves unchecked out is its commit,
not an empty folder. Each line is one row:

```json
{"index": "Topology/old-topic", "existed_at": "<40-hex commit of main>", "kind": "topic", "title": "Old topic", "modules": ["Mathlib.A", "Mathlib.B"], "to": "Topology/new-topic"}
```

- `index` is `""` or 1 to 4 components: the first matches `[A-Z][A-Za-z0-9]*`,
  the others `[a-z0-9]+(-[a-z0-9]+)*`.
- `existed_at` is a full commit of `main`'s first-parent chain, at or after the
  commit that added these pages, where the route existed; `kind` (`topic` or
  `group`), `title` (at most 200 characters) and `modules` (sorted) describe
  its owner in that commit's plan: the commit's own planner applied to its
  taxonomy and record and to the graph's modules, each taxonomy joined to them
  as the Mathlib layer joins its own.
- `to` is the route it went to, or a module (`Mathlib.M`) whose page stands for
  it; it must share a module with `modules`.

Authors write rows and reviewers check them. `python
scripts/build_mathlib_pages.py moves --base origin/main --graph mathlib-graph`
proposes a row for each index route of the base that the checkout lacks, with
a target traced by its modules; `--at <commit>` does so across one commit of
`main`; `--write <slug>` puts the rows in a new fragment, named as
`scripts/card_moves.py new-moves` names one; `--modules <list>` takes the
graph's modules from a list, one a line, instead of a `mathlib-graph`
artifact. Proposals are advice: rows are judged as below.

The route of a verified row is strongly reserved: while the row is verified, it
is never a topic's again, not even the same topic's, whether a topic or a group
held it. A topic's folder is its natural slug unless a folder of its scope, a
strongly reserved route or a topic before it in order has it; then it takes the
next of `-2`, `-3`, … that none of these and no other topic's natural slug has,
so no topic takes a route its owner keeps: a topic that returns to its old
place comes back at `-2`, or at `-3` when `-2` is another topic's natural
route. A group route is its scope's path: under the row's title it becomes a
page again, and a scope of another title keeps its page there too, with a
warning; a page is never overwritten. Of several verified rows for one group
route, the one whose `existed_at` comes latest on `main`'s first-parent chain
wins; two at one commit give a plain notice. The route of a stored or
unresolved row is only weakly reserved, which never moves a page:

1. P1, the plan with the strong reservations alone, is made first and kept.
2. A weak route is admitted only when no index page of P1 holds it. One that a
   page holds is turned away, with a warning that honouring it could move a
   live page: the row is not honoured.
3. The live plan is made with the strong and the admitted weak reservations,
   and its index routes, each with its owner, must be P1's; otherwise every
   weak reservation is dropped and the live plan is P1, with a warning.

So a weak reservation only keeps a vacant route reported as recorded: no topic
moves for it, today's planner gives the live plan exactly P1's pages, and the
check in step 3 holds a future planner to that.

### Judging rows

A row is judged where it is introduced, against the strong reservations
accepted before it: on a pull request at its head, with the base's fragments;
on `main` at the first commit of the first-parent chain whose tree has anything
at its path, as that first entry was there, with the fragments of that
commit's parent. A fragment changed after its introduction is judged as
introduced, with a warning: its later content is never honoured, and a path
whose first entry is no fragment (a folder, a link, an empty or malformed file)
introduced no row, for good. Both a pull request's check and `main` read a
path's history this one way. Each row is judged on its own, and the rows of
one fragment against one plan, P0, the judging commit's plan with the strong
reservations accepted before the fragment:

1. `existed_at` is on `main`'s first-parent chain, before the judging commit.
2. The route is an index route of the plan of `existed_at`, and the row's
   kind, title and modules are its owner's there.
3. The route is no index route of P0 (an unchanged topic cannot be said to
   have moved, and two rows cannot justify one another).
4. The target is live in P0.
5. A target that shares no module with the row makes it a plain notice.

Steps 2 to 5 recompute plans on the run's graph, which stands for a commit
only when the commit's universe inputs are the run's: the `mathlib` entry of
`lake-manifest.json`, `lean-toolchain`, `scripts/dump_mathlib_dependencies.lean`,
`scripts/extract_mathlib_graph.py` and `scripts/extract_v2_lean_dependencies.py`.
The run's universe is that of the commit that produced the graph
(`stats.json`'s `atlas_commit`), once that commit is read and its manifest pins
the graph's `mathlib_rev`. Each row gets one of four states:

- **Verified**: `existed_at`, the judging commit and the run share universe
  inputs, and steps 1 to 4 pass. Only a verified row is honoured: it is
  strongly reserved, has a notice where no page holds its route, can be a hop
  of another notice's chain, and counts when later rows are judged.
- **Refused**: a step fails where the plans can be recomputed, or `existed_at`
  and the judging commit have other universe inputs, as no run could ever have
  verified such a row where it was introduced. It has no notice and no
  reservation, and makes no other row a duplicate.
- **Stored**: `existed_at` and the judging commit share universe inputs that
  are provably not the run's, so its plans cannot be recomputed on the run's
  graph. That is no proof that it passed: it is only weakly reserved, has no
  notice, plain or automatic, is no hop, and never verifies, reserves against
  or duplicates another row. A row refused where it was introduced is at most
  stored after a later change of universe inputs, even where its route is then
  vacant and its target holds its modules, so it never gets a notice.
- **Unresolved**: its judgement needs what cannot be read, a commit, a tree, a
  copy of a file, the history below, or a graph of unknown universe. What
  cannot be read proves nothing and is never taken for absent: the row is
  treated as a stored one, and so is every row judged after it, since the
  reservations those rows are judged against are then unknown, unless what
  decides them does not depend on reservations.

On `main`, a refused, stored or unresolved row and a weak route turned away
are warnings, and the build's report lists every row with its state and its
reservation. A pull request that changes `scripts/mathlib-moves.d/`, adding,
editing or removing anything under it, or whose change to it cannot be told
because its base or the base's record cannot be read, is judged strictly: its
new rows must be verified, a row of `main` left unresolved makes it not
certified (exit status 4), and its other errors refuse it. A pull request that
does not change the record judges `main`'s rows as `main` does: whatever they
get wrong or leave unresolved is a warning, the record never fails its check,
and the GitHub Pages copy is packed. Two verified rows for one topic route make
its notice plain on `main`, with a warning; on a pull request the second is
refused. On a pull request whose base and head share universe inputs, the check
also prints, as advice that never fails: the index routes that vanish without a
row, the routes whose owner changes, and topics of one scope that share a
folder name.

A pull request that changes the record builds the site, and its Mathlib pages
job judges the new rows strictly against the base commit; that build is
advisory, and merge groups do not run it. When it did not run, the pull
request carries in its text the receipt of `python
scripts/build_mathlib_pages.py check-moves --base <base> --graph <graph>` for
its exact head, which reviewers check against the pull request and the CI
artifact. `main`'s build, every six hours, judges its rows again at their
introducing commit whenever it can. `check-moves` judges
the head commit's tree alone, never the working tree. With `--graph`, a
`mathlib-graph` artifact as a directory or as the ZIP CI serves, it is a
verification of record only when the graph has nodes (in a ZIP, exactly one
regular `stats.json` and one regular `nodes.jsonl.gz`), its producer commit is
read and is the head or a commit of `main`'s first-parent chain, its Mathlib
pin is the one that commit's manifest pins, and its universe inputs are the
head's; when the base is a strict ancestor of the head, the head adds at least
one row, and the scripts run are the head's own. Its receipt names the full head
and base, each new fragment by blob, SHA-256 and row count, each new row with
what its route shows at the head, and the graph by its producer, its pin, the
SHA-256 of its `stats.json`, its `nodes.jsonl.gz` and its ZIP, and the count
and SHA-256 of its modules with a node, sorted, one a line. It judges
`main`'s rows as `main` does: one that is refused or stored is a warning, never
an error of the change. It exits 0 when every new row is verified; 1 when a new
row is refused, the change has another error, or something established rules
certifying out, saying why; and 4, "not certified: …", when what it needs
cannot be established here: `main`'s record or a row of it, a reservation, a
witness, the base, which fragments are new, `main`'s history down to the
commit that added these pages, or the head's copy of a script or input it runs
on. That is neither a pass nor a refusal: run it again where the whole history
can be read. With `--modules`, a list establishes no graph: the receipt says it
is advisory and exits 3, whatever its rows give.

The history a row's judgement reads is `main`'s first-parent chain from the
base, or from `main`'s tip on `main`, down to a fixed floor: the commit that
added these pages, which no row's `existed_at` precedes and which no record
folder existed at (none of the commits it descends from has
`scripts/mathlib-moves.d/`). From the floor, the chain holds the first entry of
every path the record ever had, which a later commit where the folder merely
happens to be absent would not: a path used and removed before it was still
used. A fragment's stamp says when it was made, not where its path or its
witness first appears, so it never shortens the history read. What the
judgement needs from that history, which fragments are new, where each path
was first used and whether each witness is on the chain, is established down to
the floor or not at all: a chain that cannot be read down to it leaves the
rows unresolved, never new or unchanged.

A site is built and checked on its own commit's graph: `build` and `check`
refuse a graph whose producer is known to be another commit than the checkout's
HEAD, on `main` and on any pull request, in CI and outside it; in CI, and on a
pull request, a checkout with no commit fails the check too. Outside CI,
`build --offline-replay` and `check --offline-replay` take a graph of another
commit to compare older artifacts: the build's report and receipt say so, and
the check says it certifies nothing and exits with status 3; in GitHub Actions,
`--offline-replay` is refused.

A shallow checkout, as CI's, reads first what it holds, the merge commit with
its parents when the checkout keeps them, and fetches from `origin` without a
token only what it lacks: the base by its id, and, only when the base or the
head has a fragment, `main`'s whole history without blobs, reading each blob it
needs on demand. With the record empty at the base and at the head, neither
`build` nor `check`, its advice included, reads `main`'s chain. A fetch of the
history since a date would not do: Git stops such a walk at any commit that a
merged branch with an older commit forked from, however recent, so the chain it
gives can stop short of the floor. Each git command, a fetch included, may take
up to 10 minutes, and the commands that read `main`'s history for one
judgement, a build's or a check's, 15 minutes in all; that budget covers those
git commands alone, not the rendering of the pages. A command that fails, or
that the budget leaves unrun, leaves the rows unresolved, never new or
unchanged, and is never read as an answer: a commit already found stays found,
and an ancestry that cannot be read is unknown, not denied.

### Notices

From a route's verified row, the build follows the targets through their own
verified rows to a live page, an index page or a module page; a stored,
unresolved or refused row is no hop. The notice redirects only when that page
shares a module with what the route held:

- An automatic notice, "This page moved" ("This section moved" for a group),
  has a plain relative link to the page, a script that goes there with
  `location.replace`, keeping the address's fragment when the link has none, a
  refresh for readers without JavaScript, and the page as canonical.
- A plain notice, "This page was reorganised" (or "This section was
  reorganised"), has the link alone. A target sharing no module gives one; so
  do a chain that goes round, an ambiguous row, a target that cannot be
  verified and a chain with no live end, whose notice leads to the nearest live
  index enclosing the last route reached, with a warning.

A notice is never indexed and is out of the search index, the navigation and
the counts; it counts in the site's size and files. The GitHub Pages copy
stores it gzipped like any page, so there it redirects only with JavaScript,
once inflated. `build` writes the notices and lists under `moves` in its
report every row with its state, its reservation and its reason, the strong,
weak and turned-away routes, and what each route shows in the built site, the
head, the base and the graph.

`build` also writes, next to OUT and outside the published tree, the receipt of
its notices, `OUT.notices.json`, and its report, `OUT.report.json`
(`site-full.notices.json` and `site-full.report.json` in CI); `--report` writes
the same report elsewhere too. The receipt lists every row with its state, the
live plan's reservations, the count of its index routes and the SHA-256 of
those routes with their owners, and each notice with the SHA-256 of its page,
and records the build's inputs: the checkout's HEAD, the pull
request's base, whether it is an offline replay, the site's commit, the graph's
producer, pin and file digests, the taxonomy, the script, the modules with a
page and the record's entries. The report names the receipt by its SHA-256 and
tells the same decisions: how many notices there are, each row with its state,
route and target, each notice with its path, kind and target, and the
reservations.

`build` refuses an OUT that exists, and a directory at the receipt's or the
report's path, before it reads its inputs. It writes OUT, the receipt and the
report under temporary names beside OUT and puts them in place only once it has
succeeded, each in one rename: OUT first, and the report, which names the
receipt, last. A build that refuses its inputs or fails before then writes no
OUT and leaves a receipt or report already there, an earlier build's, as it
was; a build that succeeds replaces them (a link itself, not its target).

`check` holds OUT to that receipt in every mode, on `main` as on any pull
request. It takes the receipt only when it is the one the build's report names
(`check --report` takes the report from elsewhere), well formed, of the same
inputs, and consistent: its notices are what its verified rows give on its live
plan. The report and the receipt must tell the same decisions: two accounts of
one build that disagree fail the check in every mode, whatever it can read of
the record's history. It requires each notice of the receipt, byte for byte, no
other notice, every index page of that plan, no notice where the plan has a
page, no notice in the search index, and each notice's link, refresh, canonical
and script naming one address. A missing, extra or changed notice always fails
the check, whatever it can or cannot read of the record's history.

A receipt consistent in itself is not thereby the build's right decisions, and
its inputs do not authenticate them: `check` also judges the record again, on
what it can read, and reconciles the receipt's rows with it, row by row, by
fragment and line. A definite contradiction fails the check in every mode: a
row that this check judges from complete evidence, verified, refused or stored,
and that the receipt leaves out, lists in another state or reads otherwise, or
a row the receipt judged that the record, read in full here, does not have.
Where the build or the check could not read what a row's judgement needs, the
difference is a change of evidence: a warning on `main` and on a pull request
that does not change the record, and a line marked "not certified"
(exit status 4) on one that changes it, or whose change cannot be told. That is
the limit of what `check` can tell: when it cannot read the record's history,
it cannot tell a row that the report, the receipt and the site all leave out,
in agreement, from evidence it lost, and the site is then held to that account
alone. On a pull request, with `GITHUB_EVENT_NAME` `pull_request` and its base
read from `GITHUB_EVENT_PATH`, `check` fails on a new row that does not pass
and, with exit status 4, on a record it cannot establish, when the pull request
changes the record; a base it cannot read gives exit status 4 as well. Either
fails the Mathlib pages job alone. The record never fails `build`.

### Limits

- **A notice holds only while the run's universe inputs are its row's.** After
  the next change of the graph's inputs (a Mathlib or Lean bump, or a change to
  the scripts that dump and extract the graph), a row verified before it is
  stored: its notice goes, so links to the old address get the site's 404 page,
  and its route stays weakly reserved while no page holds it. A row's
  correctness is a fact about its introduction, so a required check that
  verifies each row at its exact merge would make that fact trusted; keeping
  the notice after a later change of inputs would then also take a reader that
  honours rows so admitted. The check alone does not change what this code
  does.
- **A topic that comes back to a recorded route moves with the row's state.**
  It sits at `-2` (or the next free number) while the row is verified, takes
  its natural route on a day the row is only stored or unresolved, as the
  row's weak reservation is then turned away, and moves back when the row is
  verified again.
- **No row is added until that check exists.** As an interim policy, until a
  required check verifies every row of a pull request that changes
  `scripts/mathlib-moves.d/` at its exact merge, the record stays empty: a move
  of an index page gets no row, and its old address no notice.
- **The history read grows with `main`.** On a shallow checkout, as CI's,
  judging a nonempty record fetches `main`'s whole history without blobs,
  every commit reachable from its tip: about 33,000 commits, 55 MB and a
  quarter of a minute when this was written, and about 3,000 commits more a
  day. It then reads the first-parent chain down to the floor, about 4,000 of
  those commits then. It is bounded per judgement (15 minutes of
  the git commands that read it, 10 for any one; the rendering of the pages is
  not counted), and beyond that the rows are unresolved. A
  trusted checkpoint would bound it by the history since then, as a follow-up:
  a commit of `main`'s first-parent chain recorded with the record's complete
  earlier state, every path occupied before it and how, the rows admitted
  with their reservations, and access to their witnesses. It would not replace
  that proof of occupancy and of the witnesses, only carry it.

## Building

After the site and the layer are built:

```sh
python -m unittest scripts.test_build_mathlib_pages
python scripts/build_mathlib_pages.py build site mathlib-graph site-full
python scripts/build_mathlib_pages.py check site mathlib-graph site-full
```

`build` needs the site's MkDocs environment, since MkDocs renders each page's
chrome with the site's theme, and refuses a layer of another ATLAS revision
than the site's, or, without `--offline-replay`, of another commit than the
checkout's ([Judging rows](#judging-rows)). The workflow's
`build the Mathlib pages` job runs the tests, builds and checks the full site,
keeping `main`'s for three days as the
`blueprint-site-full` artifact, then packs and checks the GitHub Pages copy
([BLUEPRINT.md](BLUEPRINT.md#the-github-pages-copy)) and uploads it as a second
Pages artifact, `github-pages-full`, once `scripts/pages_size.sh` has measured
it as the upload packs it: at most 950 MB. Deployment publishes the wiki job's
site, packed the same way, as soon as it is built; then, if the Mathlib pages
job succeeded, the `publish the full site` job publishes the packed full site
in its place. The two come from the same run, and each publishes only over a
site of the run's commit or of one of its ancestors, failing otherwise, so a
later run's site is never replaced by an earlier one's. Runs of the workflow
from before that check have no such guard: do not re-run their deployment. A
failed, cancelled or timed-out Mathlib pages job leaves the wiki job's site
published.
