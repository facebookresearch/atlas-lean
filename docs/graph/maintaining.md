# Maintaining the graph

This page is for maintainers: how the declarations sync and the graph-sync
batches keep the graph in step with the Lean, and how pages credited to Mathlib
or imported from mathgraph are kept. The rules every graph pull request follows
are in [Graph rules](rules.md).

A Lean pull request runs no sync: the next [graph-sync
batch](#graph-sync-batches) runs it over all the Lean merged since the last
batch, and so writes what each Lean pull request's own run would ([Lean pull
requests and graph pull
requests](../contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
It makes only the edits the errors below ask for, and fixes by hand each linked
page whose declaration it restates ([Writing pages](rules.md#writing-pages)). A
graph pull request that changes the Lean, such as an expansion that adds wanted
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

A link the changes leave naming a declaration the Lean no longer has, and a held
marker they leave unusable, are errors, and the run then writes nothing: relink
the row to the declaration's successor and keep its article id, or, in a graph
pull request, remove the link and keep the page as a planned page ([Writing
pages](rules.md#writing-pages)); a Lean pull request leaves a page whose own
declaration goes with no successor to a graph pull request ([Say how a pull
request touches the
graph](../contributing/working.md#say-how-a-pull-request-touches-the-graph)). So
is a row the build refuses ([Mathlib-credited pages](#mathlib-credited-pages))
that the changes add, as is a symbolic link among the files the run reads (the
graph, the Lean libraries, the baseline and the other graph files, the website
configuration), since a read or write through it could lead anywhere, a line of
a links file that is no JSON object, and Lean staged otherwise than the working
tree has it; a refused row the base already had stops a run that has something
to write. A row of one of its declarations whose page is missing, or reached
through a link, is an error too, as is such a page, or a folder the pull request
adds on its way up to the roadmap's own page, that its folder page does not
list, or whose folder page or annotation row is missing. A second run writes
nothing.

With `--check`, the run writes nothing. It prints first whether the pull request
is in step, exiting 1 when it is not, with the command that brings it in step,
and whether the pull request's graph changes are exactly what that command
writes on the base's graph, file contents and executable bits: a fresh article
id on a new row counts as the same, and every row the base has must keep its
bytes. It reads the working tree; where the index holds a file otherwise than
the working tree, staged by hand, it asks for the two to agree first, since a
commit may take either. `--report FILE` also writes the findings as JSON. The
`graph sync` check runs it on every pull request and merge group, and only
reports for now ([GitHub Actions and
publication](../infra/website.md#github-actions-and-publication)). Of a Lean
pull request, whose graph changes are at most edits to links files and to
existing pages, and of a merge group, it asks only for what the errors above
name: their missing pages, digests and part lists are the next batch's. It still
lists the pages whose declaration's docstring changed, for the pull request's
reviewer to check.

After an upstream merge, a maintainer runs the sync over the whole project:

```sh
python scripts/sync_wiki.py declarations
```

Run this deliberately after Lean updates, review its additions, and commit only
the editorial/source changes. It creates pages for new documented non-deprecated
declarations, preserves existing page prose, and reports removed declarations
and changed docstrings. Those pages include the ones of the declarations a
graph-sync batch withheld for a planned page still waiting for an editor
([Graph-sync batches](#graph-sync-batches)): link those planned pages first, or
leave what it writes for them out. It never places a new page in a card or below
one: such a page goes to the card's parent folder and is listed as unassigned,
for an editor to place in a card, and no new page takes the name of a folder or
an address the move ledger records. It also refreshes the source-derived area
catalog and coverage metadata without replacing page prose. A row the build
refuses ([Mathlib-credited pages](#mathlib-credited-pages)), such as a flagged
row that also names a declaration of this project, is reported as an error, and
the run then writes nothing: such a row neither keeps a declaration from its
page nor places one. It edits within a folder page only where every line of the
page is simple: a blank line, a heading, a single-line `- [title](../page)` item
with plain text after it, or a line of plain text that opens no other block,
with no item next to text. On any other page, a new page's item goes at the end,
after a blank line, and is reported for an editor to place; a page with raw HTML
or a code fence is left as it is and the new page reported as an error. A part
list on a page that is not simple is left as it is and reported too. Every edit
is checked before it is written: Autoform's check of what the website may
publish must pass on the page, as `autoform render` would otherwise show it as
typed, with no link, and the text it publishes is rendered with the website's
Markdown extensions, read from `website/mkdocs.yml`, and read as a browser
builds the page. An edit that would lose a link, move a heading or its id, or
not show the new link where it belongs is left out and reported the same way,
and a line of a part list that the refresh replaces or removes is reported when
it differs from the part's own entries.

An annotation can hold its declaration back: its page states the mathematics
while the declaration is false, vacuous or otherwise does not say it, or the
declaration is private. The row then has no `object` and names the declaration
under `org.atlas-wiki`, as
`"held": {"declaration": "<Lean name>", "reason": "<false, vacuous,
unsatisfiable, mis-specified, module-private or private by design>", "issue":
<number>}`, where `issue` is the issue, or a list of issues, that tracks the
Lean fix; a declaration private by design has none, and its marker goes once the
declaration is public. When a declaration has several problems, `reason` names
the one in its statement. `declarations` gives a held declaration no page and
lists it as held; `lean-facts` gives the held page the declaration's kind, or
the theorem kind a page stating a result held back as a definition records, so
it counts as a statement not yet in Lean ([Writing
pages](rules.md#writing-pages)), private by design or not, unless its marker is
one `declarations` reports below, such as one naming a declaration the Lean
index does not resolve or that an earlier row holds back, whatever kind the row
records. In `declarations`, a marker that names no declaration, sits on a linked
row, names a declaration the Lean index does not resolve, or holds back a
declaration that another row links or holds is reported as an error, and the run
then writes nothing. The build's own steps (the extraction, `lean-facts` and the
cards) likewise refuse, before writing, a held row that credits a declaration,
of this project or of Mathlib, and a held declaration that another row credits.
Relink the page once every listed issue is fixed and the declaration states what
the page does: restore its `object` and remove `held`.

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

`scripts/wiki-sync.json` is the reviewed docstring-digest baseline. Removed
declarations' pages are kept as unlinked mathematical pages during rendering
until an editor resolves the report; no old Lean-source link is fabricated.
Unlinking takes out the Lean links that name the removed declaration, with its
kind and status; the row's other declarations of this project stay as references
(role `uses`), so that none of them takes the page's credit, and its other links
stay. A module and name an earlier sync wrote on the row go too, so that no
later pass reads the page as another declaration's.

Every page under `blueprint/roadmap/` needs a row in `blueprint/links/`;
`lean-facts` fails on a page without one. A folder page takes the navigation of
its sibling folders. A display formula `$$…$$` must be a Markdown block of its
own, with a blank line before and after it; inside a list item, indent it by
four spaces like the item's other paragraphs. Otherwise it renders as `$`,
inline math, `$`. The website check fails on such an unpaired delimiter, and on
a `$` attached to TeX-shaped text. Markdown drops the backslash of `\$`, so
write a literal dollar of that shape as `&#36;`, or inside inline code.

Changing AutoformBot requires a reviewed `.github/autoform-ref` update and
passing tests. The workflow has no automatic pin push, upstream-sync bot,
model-driven audit, or required personal token.

## Graph-sync batches

A graph-sync batch is one pull request that brings the graph in step with all
the Lean merged into `main` since the last batch. For each documented
declaration merged without a page it adds the page and its annotation row and
lists the page on its folder page; it writes the docstring digests the scoped
sync writes; it places new modules in `scripts/taxonomy.json` and drops the
places of modules that are gone; and it links a planned page that a merged
pull request's `Graph:` line names to that pull request's one candidate for it,
when it has exactly one. One batch is open at a time, made on a fresh
`main` every one or two hours by whoever runs the batches. So `main`'s graph
trails its Lean by about one batch, plus the batch's review and queue time.
The website builds from `main` every six hours, so a merge can wait about six
hours for the next scheduled run, plus build and publication time.

```sh
git fetch https://github.com/facebookresearch/atlas-lean.git main
git switch --detach FETCH_HEAD
python3 scripts/graph_batch.py make --body ../batch.md
```

`make` runs on a clean checkout, with Autoform and the website's Markdown
installed as for the sync ([Local environment and
tests](../infra/website.md#local-environment-and-tests)), and reads the merged
pull requests' descriptions and GitHub's rendering of them with `gh`, logged in
(`--bodies FILE` gives them as JSON instead; a description given unrendered
places or links nothing). It also reads those of the ranges of the merged
batches whose range reaches past its base, to count the pages they left for an
editor (below) when its description needs to: a `--bodies` file lacking one of
them makes `make` warn before the sync, and stop after its commit if the
description does need that range; without the file, `gh` fetches them. Write the
description outside the checkout, as above: a file left in it stops the next
`make`. It starts from the commit the last batch brought the graph up to, which
that batch's commit names in a `Graph-sync-through:` trailer
(`python3 scripts/graph_batch.py base` prints it). The last batch is the newest
merged pull request whose head is a batch; a commit within a merged branch never
counts. The first batch gives its base with `--base`; a later one may give an
earlier commit, never a later one, which would skip Lean. Then it:

1. places each module that neither its own placement nor its folder's covers: as
   a merged pull request's `Place:` line asks, for a module that pull request's
   merge changed; else, for a module new since the base, where the module whose
   declarations it took, by name, is placed, as a proof takes the place of the
   wanted statement it moves. It never places a module that already has a page
   outside the topic it would get, since the sync moves no page: placing that
   one is a graph pull request that moves its pages too. A module it cannot
   place goes to its subject's `not-yet-classified/` folder, as the sync puts
   any unplaced module; one in a folder that is no subject gets no pages, and
   placing it later is a graph pull request that also runs the sync over the
   whole project ([Maintaining the graph](#maintaining-the-graph)) to write
   them. For the same reason it never places a module older than the base in
   such a folder, whose older declarations the scoped sync would leave without
   pages;
2. drops the placement of each module that no longer exists, as a file or as a
   folder;
3. links the planned pages that the merged pull requests' `Graph:` lines name,
   where it can tell which declaration states each, and withholds the pages of
   the declarations that may state one it cannot link (below);
4. runs the scoped sync over every Lean change since the base, on `main`'s graph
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
website's build, and which the page did not have on `main`: `make` renders each
page it adds or changes, as Autoform publishes it, with the website's Markdown
(`website/mkdocs.yml`'s extensions), runs the website's own check for such a
delimiter (`scripts/check_blueprint_site.py`) on it, and names each page, with
the declaration whose docstring the page's text is, its file and its line. Fix
that docstring on `main` first, in a Lean pull request, with no space just
inside the `$` signs of a math span and a `$` that is no delimiter in code, and
make the batch after it. `make` also warns of a math span there that opens or
closes on a space, such as `$G = $`, which the website shows as typed though its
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
graph](../contributing/working.md#say-how-a-pull-request-touches-the-graph)),
and a Lean pull request may not link a planned page itself. `make` reads those
ids after the merge as it reads `Place:` lines, and a line it leaves out gets a
note, as does a merged pull request whose description it does not have. For an
id that names a planned page of `main`, a page whose row has no Lean link, each
pull request that names it has as candidates the documented declarations its
merge adds, documents, makes public or undeprecates, compared with the merge's
first parent, whose sort fits the kind the page records: a theorem or a lemma
for `theorem` or `lemma`, a definition for any other kind. A candidate is in the
page's module or topic when the taxonomy, as the batch writes it, places the
candidate's module, by the module's own entry or its folder's, in the topic
whose folder holds the page, in it or in a part, a card or any folder within it;
a page right in a field's folder is in no topic here, as any topic of the field
could have put it there. The batch links the page when exactly one pull request
names it and exactly one of that pull request's candidates is in the page's
module or topic, which the batch would give a page and which may state no other
page a `Graph:` line names. It links no node still to expand, which an editor
expands or links ([Expanding a node](rules.md#expanding-a-node)); no page that
holds a declaration back; none that records no kind, as it cannot tell which
sort of declaration states it (a card's main statement, say, must be a
definition or a result, as its card says); none that records the kind
`instance`, as an instance gets no page and so is never a candidate; none whose
own `## Depends on` or `## Proof depends on` links any page, as the
declaration's Lean must record the page's prerequisites ([Writing
pages](rules.md#writing-pages), "Leave no gaps") and the batch cannot tell
whether it does; none that Autoform cannot read, or whose dependency sections
the batch cannot drop exactly as Autoform reads them, such as one under a
heading in another case; none that its folder page does not list; none whose row
holds more than its subject, its id, its kind, its counterparts and its seed
(`seed`); and none when no row it can write credits the candidate, as when the
links folder's defaults credit otherwise. Linking writes what a linked page
needs, as an editor would ([Writing pages](rules.md#writing-pages)): the page's
row gets the Lean link the sync gives a row it writes, and loses the kind and
the counterparts a linked row does not carry; the page keeps its article id and
its text, and loses its own `## Depends on` and `## Proof depends on`, which
link nothing then and which `lean-facts` writes for a linked page from the Lean.
The sync then gives the declaration no page of its own and writes its docstring
digest.

When the batch cannot tell, it links nothing, and of the candidates it would
give a page it gives none to those in the page's module or topic, or to any of
them if none is there, of each pull request that names the page: it passes them
to the sync's `--withhold`, which records their docstring digests as it does a
held declaration's. Nothing in the graph records that they were withheld: the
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
`STATING` itself, or one it does not withhold for the page, or one that another
release names too or releases, as a declaration has one page; of a declaration
another page left for an editor withholds, unless it is released for that page
too; of a page created after the base whose article id a file under
`blueprint/links` holds at the base in any form, such as a row the batch cannot
read; or naming a pull request that has merged already. The commit records each
release in a `Graph-sync-release:` trailer, which `verify` reads to reproduce
the batch, and the description lists each page under "Planned pages released for
a split", with its pull request, the declaration it links the page to, the
declarations released and those still withheld, or, past the bound, how many of
each. The split pull request targets `main`, and is open and approved before the
batch merges: `make` cannot see a review, and reminds the batch maker to confirm
it. After the batch merges, each split pull request is refreshed with `main`
merged in, and approved again at its new head before it is queued. The split
edits the page's row, beside which the batch may write a new row, and git takes
two such changes as one conflict: `make` and `verify` try that merge for each
release, reading the links file as the sync does, and `make`'s warning and the
description name each split whose refresh conflicts.

**Held pages.** `make --held FILE` takes a hold list: one article id a line,
`af_` and 24 lower-case hexadecimal digits, maybe followed by a `#` comment,
with blank lines and `#` comments between; any other line stops `make`. A
planned page on it that a merged pull request's `Graph:` line names is never
linked, whatever its candidates: the batch leaves it for an editor, with the
reason that it is on a hold list, and withholds its candidates as for any page
it leaves so, which still count as candidates of the other pages. `make` refuses
a release of a held page. The commit records each such page in a
`Graph-sync-held:` trailer, in the order of the article ids, and the description
counts them; `verify`, of the batch or of a refresh of it, and the description's
count of what an earlier batch left read the hold list from these trailers
alone, and `verify` refuses a batch whose trailers are not exactly the pages its
link plan then holds. An id on the list that no such line names, or that names
no planned page, changes nothing: with none held, the commit, its message and
the description are as without `--held`. Every batch trailer, base, through,
release, held or withheld, is read from the commit's trailer block, its last
paragraph, as git reads it: a line that looks like a trailer anywhere else in
the message is prose, and a block with a `Graph-sync-` key in any other spelling
than `make`'s, which git reads in any case, holds no trailer.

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
later pull request in the batch renamed it, the batch also withholds what the
pull requests that took it away added, in any module, of its sort, in the page's
topic or in the topic of the declaration it replaced (where its module's pages
go), wherever each goes after, one of which may be what it became, whatever else
keeps the page from being linked. It follows the candidate through the pull
requests that move it to another module, and what it became through later
renames. When it was the page's one candidate in its topic, or, with none there,
its one candidate, the batch links nothing either and lists the page for an
editor. Until the editor does, a later batch, which sees only the pull requests
merged after its own base, may link the page to a later pull request's one
candidate in its topic: the declarations withheld before then get their pages
only from such a batch. If none of them states the page, a graph pull request
runs `python3 scripts/sync_wiki.py declarations --base <that
base>` and keeps only what it writes for them. A run over the whole project, or
from an older base, writes their pages too, with those of every other documented
declaration that has none ([Maintaining the graph](#maintaining-the-graph)):
before it, link the pages still waiting for an editor, or leave out what it
writes for their declarations. A planned page named with no candidate the batch
would give a page, and any id that names no planned page or that several rows
have, changes nothing, and the description lists it; the ids of pages linked
already, the most common, it lists by the pull request that names them.

A batch's description has `Graph: batch` and names no issue ([Graph
PRs](../contributing/working.md#graph-prs)). `--body FILE` writes it: the
placements, each with where it comes from; the placements dropped; the planned
pages linked, each with its declaration, the kind the page recorded, the
declaration's own and the pull request whose `Graph:` line names it ("linked
`af_…` (kind `k`) to `Decl` (a Lean `kw`), from #N's `Graph:` line: `page`");
the planned pages left for an editor, each with why, the pull requests that name
it and the declarations given no page; the new modules left unplaced, and the
changed ones that get no pages, in a folder with no subject; what `make` left
for an editor (lines it could not follow, modules it could not place); the
sync's own items for an editor, such as part-list lines its refresh replaced;
the folders it leaves with more pages directly in them than `autoform audit`
allows (`overfull-container`: 24, or 120 for a `navigation: module` page and 64
for the roadmap's subject index, counted as Autoform counts them), those it
takes past their limit and those past it already that it adds to, which an
editor regroups in a graph pull request, as a batch is exactly what `make`
writes; the pages whose declaration's docstring changed while no pull request
recorded its digest; and the other pages `Graph:` lines name, left as they are.
GitHub takes a description of at most 65,536 characters, and the tools that open
the pull request may count bytes: while this one would hold 58,000 bytes or more
in UTF-8, the list whose short form saves the most gives way to it, one list at
a time, which says how many entries the list holds and that `verify` prints them
all. Before any list loses an entry, the folders past Autoform's limit give way
to a short line each, with how many pages each holds, its limit and how many it
held before. The planned pages left for an editor give way last, once no other
list can: first to a line a page, with the pull requests that name it, the short
names of its reason and how many declarations the batch withholds for it, whose
names `verify` prints; then, still too long, the pages that an earlier merged
batch left the same way, for the same reason, withholding the same declarations
and named only by pull requests that batch covered, are counted under that
batch, while pages newly left, pages released for a split and pages whose reason
changed keep their lines; and last, each page is given by its article id and the
pull requests that name it, on a line for each kind of reason. That list is the
only record of the declarations a batch withholds, so no page goes unaccounted
for in it, and `verify` prints it in full. Once the description fits, the lists
that gave way take back their longer forms, the last to give way first, as far
as the bound allows. If the description still holds 58,000 bytes or more once
every list has given way as far as it can, `make` stops with an error: split the
range, making the batch on a checkout of an earlier commit of `main`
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
- its graph in step, with changes that are exactly what the scoped sync writes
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
pages to check. The pages are the sync's, made from docstrings that the Lean
pull requests' reviews covered. For each page under "Pages to check", the
reviewer compares the page with its declaration's new docstring, and opens a
page-problem issue for one that no longer matches: once the batch writes the new
digest, no sync reports that page again. Each planned page the batch links is
compared with its declaration as any linked page is ([Writing
pages](rules.md#writing-pages)), starting with the kind the page recorded and
the declaration's own, which the description gives. A link to a declaration that
does not state the page is a finding: close the batch, and before the next
batch, fix `main` in a graph pull request: link the page to the declaration that
states it, or give the declaration its page, as the sync from the batch's base
writes it (above), so that it is no candidate any more. A link to the
declaration that states the page, whose page only needs restating to match it
(dropping a hypothesis the declaration does without, say), is no reason to close
the batch: open a page-problem issue for the page, as for a page to check. For
each page released for a split, the reviewer checks that the declaration the
release names as the one its split links the page to is the one that split pull
request's diff links it to, and that the diff credits none of the declarations
the release gives pages, as a split that writes their pages itself would (by the
graph pull request route above, say): otherwise one declaration may be credited
twice once the split merges. A release that does not match is a finding: close
the batch, and make it again with the release corrected.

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
`Graph-sync-through:` commit, when they are the only files git cannot merge: the
digests key by key, the placements module by module, with the batch's own
placements written onto `main`'s file as `make` writes them. A digest or a
placement that one side adds, changes or removes is that side's, one both set
alike stays, and one they change differently, a removal against a change
included, stops it. When it passes,
`python3 scripts/graph_batch.py refresh <head>`, run from an up-to-date checkout
of `main`, commits a merge of `main` into the pull request's head, the batch or
its last refresh, whose tree is always the batch's own merge into `main`, never
the head's. It prints a description that names the commit of `main` merged and
every placement and digest taken from it, or, when they are too many to list,
their counts, and `--keys-file replies.md` writes the comment that names their
declarations, in parts of under 60,000 characters (`replies-2.md` and on) when
one is not enough. It refuses a head that merges cleanly, and a head or a batch
that git cannot merge into `main` in any other file; for a refresh of a refresh,
also a digest that the batch and `main` had changed alike by the head's own
refresh and that `main` changes after it, and a tree other than the one the
head's own merge into `main` gives: make a new batch then. `verify` on the new
head checks the batch as before, checks that each refresh is exactly what
`refresh` writes, tree and message, computed by the same function, and runs the
scoped check on the newest refresh, or on its merge into a newer `main`.
`verify <head> --refresh-of <batch>`, with the batch's full commit name, checks
only that much and that the batch is a batch of `main`, skipping its recompute,
and says the batch was not verified: a reviewer runs a full `verify` of the
batch once, then `--refresh-of` on each refreshed head, which still needs a
fresh approval at its push. A batch merged through such a refresh counts as
merged. A merged head whose message's first line is a refresh's subject,
`Refresh the graph-sync batch <12 hex> with main at <12
hex>`, but that fails that check stops `base`, `make` and `verify`, naming its
merge, wherever it lands after the last batch's `Graph-sync-through:` commit.
Once that merge is understood, a reviewed pull request adds its full commit
name, a space and the reason to the code-owned
`scripts/graph-batch-resolved.txt`, and the three pass over it, as the list on
the `main` being checked says; a malformed line there stops them too. Every git
command the tool runs reads git's own defaults for the settings that change a
merge or a checkout, and its merges take attributes from the tree alone. It
refuses to merge with a configured merge driver that a merge would use, and to
run at all when `$GIT_DIR/info/attributes` has a line that is neither blank nor
a comment, as git applies that file above the tree's own attributes, so a
runner's configuration does not change what it certifies. Verify from a clone
whose `info/attributes` has none, or comment its lines out. The tool needs git
2.43 or later, for the `--attr-source` its merges pass, and refuses an older git
first; a failure of git itself stops it as the runner's, never as a merged
claim's. **Publishing a refresh:** its first parent is the pull request's
current head, so pushing it to the pull request's branch is a fast-forward that
needs no force; its second parent is the commit of `main` it merges, so the pull
request, whose changes GitHub shows from its merge base with `main`, shows only
the batch's changes and the regenerated digests. Push it as `refresh` wrote it:
a refresh whose message was edited is refused. The message carries none of the
batch's trailers: `verify` takes the releases and the hold list from the batch
commit itself, where the refresh's first-parent line starts, which no refresh
changes. Its author and committer are whoever runs `refresh`, as for `make`. The
comment that `--keys-file` writes goes with the push. The push dismisses the
approvals: the code owner approves the new head once its reviewer has run
`verify` on it and read the digests and placements taken from `main`.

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

## Mathlib-credited pages

A page may state a Mathlib declaration instead of an ATLAS one when the graph
needs a result or concept that only Mathlib proves: for a card, as a
prerequisite a planned page lists, or as an entry of a reviewed mathgraph
manifest ([mathgraph-import.md](../mathgraph-import.md)). Its annotation, in its
subject's links file like every other ([Placing pages](rules.md#placing-pages)),
names Mathlib's repository in its Lean link and says so in Autoform's extension:

```json
{"subject": [{"type": "generic", "uri": "../roadmap/<folder>/<page>.md"}], "id": "af_...",
 "object": [{"type": "lean", "uri": "https://github.com/leanprover-community/mathlib4",
             "location": {"declaration": "<Mathlib name>", "module": "<Mathlib module>"}}],
 "extensions": {"org.autoform": {"mathlib": true}}}
```

Autoform shows it as in Mathlib, and it is never a task ([What the tools
own](rules.md#what-the-tools-own)). Its page states what the declaration states
([Writing pages](rules.md#writing-pages)) and commits no dependency section
([What the tools own](rules.md#what-the-tools-own)). The `mathlib` flag is what
credits Mathlib: a Mathlib link on a row without it is a reference, which leaves
the page's own declaration its credit. The build reads every row as Autoform
does, over the links folder's defaults: a link with no `uri` is a Lean link to
this project, and a link with a `uri` but no `type` is no Lean link at all. The
defaults never set `kind` or `status`, which the build derives for each page
from the Lean (or, for a page with no Lean link, as [Writing
pages](rules.md#writing-pages) says). A page's own declaration is its Lean link
to this project with role `states`, or its only such link when none has a role,
never the first by position. A link of another type (PDF, HTML, LaTeX, generic)
is a reference, whatever its role; so is a Lean link to another repository, but
one with role `states`, like a link of a type Autoform does not know with that
role, says the page is stated elsewhere, and the page then credits none of this
project's declarations. A flagged row names exactly one Mathlib declaration, in
a Lean link to Mathlib's repository, and none of this project. A row's subject
names its whole page: a percent-encoded spelling is the same page, while a
subject with a query, a fragment or a location names only part of one, and
Autoform leaves such a row out. A page has one row, a row names a page that
exists, a folder page's row credits nothing and has no `kind` or `status`, and a
declaration has one page; otherwise the build stops before writing anything. A
row an earlier sync wrote with only a module and a name counts as the one
declaration the Lean index gives it, and as none when the index gives none or
several. The extraction, `lean-facts` and `declarations` decide so, and stop
when it and another page stand for one declaration, or when the row also holds
that declaration back; `lean-facts` then gives the build's row that
declaration's Lean link, which Autoform and the cards read as any other.

The build lists such declarations (`sync_wiki.py mathlib-names`, whose output
may not lie inside `blueprint/`), imports their modules in the dependency dump,
and records which of them each page and each of them reaches, through the
constants no page credits, the project's and Mathlib's alike, by the rules of
the [Source ownership](rules.md#source-ownership) list: a statement through what
those constants state, a proof through everything they use, their types
included. A page depends on such a declaration only where its statement or its
proof names it itself (a definition's body and an inductive type's constructors
count as its statement): one it reaches only through other constants gives the
page no edge to it. `extract_v2_lean_dependencies.py --registry` writes that
registry beside an unchanged `build/lean-dependencies.json`, with the digest of
the credited names, of the rows' `duplicates` lists, of the dump and of that
extraction, Mathlib's revision, and a format of its own. `lean-facts` and the
cards take the registry only beside the extraction it was written with, and only
for their checkout's credited names and `duplicates` lists: a `duplicates` edit
can change the bridges and leave the extraction as it was. Like that extraction,
it holds only for the dump and the checkout it was made from, which they cannot
check otherwise, so the `build the wiki` job makes all three in one run. Before
it writes either file, the extractor refuses a dump that is not in the current
format, was made at another Mathlib, is not one whole stream (its header first,
its footer last, rows between), has a row unlike those the dump writes, or does
not answer exactly the listed names. `lean-facts --registry` checks that the
registry is well formed, in the current format, and was made from the checkout's
credited names and `duplicates` lists at its Mathlib, that its found and missing
names split those names, that each of its edges joins a declaration a page
credits to one it found and none is both kept and left out, and that a module a
row names is the declaration's, before it writes anything; with or without the
registry, it also stops when the extraction has no row for a declaration a page
credits and the Lean sources declare, which means it was made for another state
of the graph. It then gives each page its declaration's kind and its
dependencies on the other pages, as for an ATLAS page. As there, they are
dependencies among the graph's pages: a page with none has no prerequisite among
them. A credited name the build does not find in a Mathlib module, or that is a
declaration of the project, unlinks the page with a warning, as a removed ATLAS
declaration does: its Lean link, kind, status and `mathlib` flag go, so the page
no longer shows as in Mathlib, and its other links stay; it then takes only a
kind its row records ([Writing pages](rules.md#writing-pages)). A row that names
no module is looked for only in the modules the build imports. A Mathlib bump
that moves a credited declaration to another module stops `lean-facts`, which
names the new module, until the row names it: the bump updates the row in the
same change.

## Pages imported from mathgraph

`scripts/import_mathgraph.py` adds pages adapted from mathgraph, Jack McCarthy's
graph of textbook results, from a manifest reviewed row by row
([mathgraph-import.md](../mathgraph-import.md)): planned pages, and pages
credited to a Mathlib declaration ([Mathlib-credited
pages](#mathlib-credited-pages)). The annotation of such a page records its
origin under `org.atlas-wiki` as
`"seed": {"source": "mathgraph", "node": "<node id>", "revision":
"<commit>"}`. A planned page also lists there each prerequisite not yet linked
by the import, in `"pending": [{"key": "<mathgraph key>", "kind": "statement" |
"proof", "reason": "<reason>"}]`; a pending entry does not imply that no page
states it. Such a planned page is then a [node still to
expand](rules.md#nodes-still-to-expand): it carries `not_ready`, and its
`## Expansion` section names the prerequisites a good expansion links. A
Mathlib-credited page has no pending entries, no `not_ready` and no
`## Expansion`. The importer never edits a page it imported again. An editor who
links a prerequisite under `## Depends on` or `## Proof depends on` removes its
entry in the same change, and `## Expansion` and `not_ready` with the last one;
no tool makes or checks that edit. After the import a page is edited like any
other; `scripts/mathgraph-map.jsonl` keeps the digests of mathgraph's text, so
that a later release can tell what a later mathgraph revision changed.
