# Graph rules

The graph covers the maintained libraries: `MathlibExt`, `CSLibExt`,
`PhyslibExt`, `Domains` and `WantedExt`. These rules apply to every pull request
that changes the graph
([which files](../contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
Reviewers hold graph PRs to them
([Wiki and graph PRs](../contributing/reviewing.md#wiki-and-graph-prs)).

They extend AutoformBot's
[blueprint format](../../autoform/autoform_cli/reference/blueprint-format.md)
only where ATLAS needs it; for anything the format lacks, change the format in
`autoform/`. [Graph PRs](../contributing/working.md#graph-prs) says how to open one,
and [Maintaining the graph](maintaining.md) covers the declarations sync and the
special rows: held declarations, duplicates and Mathlib-credited pages.

## Source ownership

- `graph/roadmap/`: the pages and their reading order.
- `graph/links/`: one annotation per page, with its stable `id`, its Lean
  link and navigation data.
- `scripts/taxonomy.json` and `graph/atlas.json`: where subjects and
  modules sit.
- Card records in `graph/links/`, and the move ledger: the cards, and the
  addresses that moves retire ([cards.md](cards.md)).
- `scripts/mathgraph-map.jsonl`: the imported mathgraph results and their pages
  ([The map](maintaining.md#the-map)).
- The Lean: declaration kinds, statement and proof status, and dependencies.
  The value of a definition (`def`, `abbrev`, `inductive`, an `instance` of
  data) adds statement dependencies; a proof (a theorem, an `instance` of a
  proposition, an `opaque` body) adds proof dependencies only.

## Writing pages

- **State what the declaration states,** for a mathematician who reads no Lean:
  in standard notation (`$P_i$`, not `P i`), introducing every symbol, with
  every variable, hypothesis and typeclass assumption, and every convention that
  changes the meaning (`x / 0 = 0`, truncated subtraction, a `[NeZero q]`
  argument). Unfold the project's own definitions in words, say which degenerate
  cases the quantifiers include (zero, the empty set, a hypothesis that cannot
  hold), and keep the exact strength of each relation and connective (`≤` or
  `<`, an implication or an equivalence). Fix the Lean docstring too, in the
  same PR or a linked issue: the sync reports drift one way only. If the
  declaration is false, vacuous or mis-specified, the page states the source's
  mathematics and holds the declaration back
  ([Held declarations](maintaining.md#held-declarations)).
- **Link only a declaration that states the page's main result.** Never move
  the main result into the Remarks to fit a link: leave the page planned, or
  unlink it. The source's claims beyond the statement go under `## Remarks`,
  in a paragraph that opens "The source's claims beyond the statement above.":
  paraphrases in your own words, each credited with a locator, followed by a
  note such as "The source is an unrefereed preprint." when no settling source
  backs it. Copy no text verbatim unless the source is in the public domain or
  under a permissive license
  ([atlas-quoting-sources](../../.agents/skills/atlas-quoting-sources/SKILL.md)).
  Where another page states a claim, link that page instead. Anything else, a
  derivation or a counterexample, goes in the issue or PR description. A
  docstring that the sync turns into a page follows the same rule, and a Lean
  PR that restates a linked declaration fixes its page
  ([Say how a pull request touches the graph](../contributing/working.md#say-how-a-pull-request-touches-the-graph)).
  These rules hold for what a PR writes or changes; they do not sweep pages
  already on `main`.
- **Be unambiguous.** A planned page, one with no Lean link (held pages
  included), states its result precisely and cites the source it follows. It
  is reviewed against that source.
- **Rest on settled sources.** Every clause that a PR adds or changes on a
  planned page rests on a source that settles it:
  - Refereed work, a published book, monograph or accepted thesis, and a
    specification at a fixed version settle what they prove, define or
    specify. A curated reference such as the Stacks Project, a survey or
    lecture notes, cited at a fixed version, settle what they present as
    established, unless its only proof is in unrefereed work.
  - A complete, checked Lean proof settles what it proves: no `sorry`, and no
    axiom beyond `propext`, `Classical.choice` and `Quot.sound`. In this
    repository the required build checks that; elsewhere the proof must be in
    a public library at a fixed version, with a documented check that it
    proves a named Lean statement. It settles exactly that statement: say when
    it covers only a special case or a statement of another form (unless the
    two are shown equivalent), and never say that Lean proves more than the
    linked declarations do. A refutation settles only the form it refutes;
    when that form is a special case of the page's statement, the statement's
    refutation follows.
  - A credit to a source, or a locator or claim about it, that was not checked
    against the source first-hand ends with the marker
    ` (not read; unverified)`, placed right after the full locator (or, without
    a locator, before the clause's final punctuation). The marker states
    verification status only and makes no judgment about the author. For a
    work the maintainers have listed, it is required, whether or not the work
    was read, exactly when the credit was first written after the listing and
    the same person has no earlier record crediting that work that GitHub dates
    before the listing (a pull request, review or merge); the maintainers apply
    this part in review. A contributor's own agents posting under the
    contributor's account count as the same person.
  - A paper accepted but not yet published settles what it proves when its
    acceptance is public and dated. Say so, as in `The arXiv listing states
    the paper was accepted to <journal> (arXiv:<id>v<k>, listing read
    <date>).`, or name the journal's list and the date read; never call it
    published.
  - Nothing else settles anything: preprints, drafts, talks, blog posts,
    online answers, open wikis (Wikipedia, nLab) and problem lists, though a
    page may cite them beside a settling source. One exception: a page that
    states a conjecture or open question as such is settled by the source that
    poses it.
  - A consequence is settled only by a source for the implication, or by its
    own Lean proof. A status line is dated, says how the result is known and
    cites its sources at fixed versions.
  - Leave a new planned page out until its statement is settled. A clause a
    PR leaves as it is stays, and so does what a PR needs to hold back or
    unlink a declaration. A reviewer may open a page-problem issue for an
    unsettled clause; a status update to an approved PR comes in a follow-up.
    Folder pages are outside this rule; a card's folder page follows
    [cards.md](cards.md).
- **Leave no gaps.** A planned page writes its own `## Depends on` and
  `## Proof depends on`, which count toward its readiness. It links a
  declaration only once that declaration states the page and its Lean records
  the page's prerequisites ([Expanding a node](#expanding-a-node)); it then
  drops those sections.
- **Count what is not yet in Lean.** A planned page that states a result
  records its kind in its annotation,
  `"extensions": {"org.atlas-wiki": {"kind": "theorem"}}` (or `lemma`, `def`,
  `abbrev`, `instance`, `structure`, `class`, `inductive`, `opaque`), and
  `lean-facts` refuses anything else. A held page takes its declaration's kind
  (a `theorem_wanted` is a theorem), except that a result held back as a `def`
  of a proposition records `theorem` or `lemma`. Such a page counts as a
  statement not yet in Lean, becomes a task once ready, and keeps its topic
  from reading as proved, so it lists every page its statement uses under
  `## Depends on`, planned ones included.
  - A page whose main statement is a definition records a definition kind,
    even if it also proves results, which count on pages of their own. A page
    whose main statement is a result records `theorem` or `lemma`.
  - An exposition records no kind. Nor does a page whose row names one of this
    project's declarations as a reference. A page whose result the Lean states
    under a declaration it does not link is relinked, not given a kind.
- **One page per result.** Search the pages
  ([Searching the wiki](#searching-the-wiki)) and pinned Mathlib first, and link
  an existing page instead of restating it. Pages for documented declarations
  come from `sync_wiki.py declarations`; a hand-written second page splits the
  node. When the Lean states a result twice, the page credits one declaration
  and lists the others under `duplicates`
  ([Duplicates](maintaining.md#duplicates)).
- **Write maths the website renders.** A display formula `$$…$$` is a
  Markdown block of its own, with a blank line before and after it, indented by
  four spaces inside a list item; otherwise it renders as inline math. The
  website check fails on an unpaired delimiter or a `$` attached to TeX-shaped
  text. Markdown drops the backslash of `\$`, so write such a literal dollar as
  `&#36;` or inside inline code. MathJax has only the TeX packages base, ams,
  boldsymbol, mathtools, braket, mhchem and amscd (`CD` diagrams): any other
  command, such as `\def`, `\href`, `\label`, `\DeclareMathOperator`,
  `\cancel` or `\color`, shows in red and does nothing. An inline formula wider
  than its paragraph is cut at its edge: write it as a display, which scrolls.
- **Prose is timeless.** Don't describe the library's state ("not formalized
  yet"): the website shows status. A dated status line is fine.
- **`## Informally uses`** lists results the cited proof uses but the Lean need
  not. It links existing pages, never the page itself, closes no cycle and
  never counts toward readiness.

### Searching the wiki

Search with `autoform search graph '<words>'`, by a few distinctive words of
the statement, and again by a Lean name when you know one. A page is a hit only
when each word occurs in its title, Lean name, path or statement, or in the
title of a page that contains it, with no synonyms or prefixes: `indices` does
not find `index`, and `S^1` does not find `S¹`. A result is new only when
retries with fewer words, and under the usual other names of its objects, find
no page stating it. Bound the output with `--limit`, never with `head`, and
narrow a query whose count shows the limit cut it short. A more general page, a
special case or a similar result does not replace the page you need; link it
where the page uses it.

## Nodes still to expand

- **Mark a node still to break down `not_ready`:** a planned page whose
  annotation has `"extensions": {"org.autoform": {"not_ready": true}}`. Its
  page says what the node covers, which sources it follows and what a good
  expansion contains. It is never a task to state or prove, and it keeps its
  folder from looking finished. Breaking it down is a graph task
  ([Graph tasks](../contributing/picking-work.md#graph-tasks)).
- **An expansion replaces the node:** follow
  [Expanding a node](#expanding-a-node). A new page that is still high-level is
  a new marked node.

## Placing pages

- **A page sits where `scripts/taxonomy.json` places it:** subject, field, any
  depth of subfields, then topic folders. A subject with fields holds only
  field folders, and `not-yet-classified/`, titled "Unsorted yet", holds
  modules the taxonomy has not placed. A card may group pages inside a topic
  ([Cards](#cards)).
- **Every page and subfolder is listed on its folder page** (`README.md`). The
  lists are the website's navigation: an unlisted planned page or subfolder
  does not appear.
- **Each page has one annotation,** in `graph/links/<Subject>.jsonl`
  (`roadmap.jsonl` for the root page), naming at most one Lean declaration; a
  folder page's row takes its sibling folders' navigation.
  `autoform links set` does not write these files.
- **Moving a module or folder changes `scripts/taxonomy.json` in the same PR**
  ([Moving a page](#moving-a-page)). A Lean PR that moves declarations to a
  new module leaves this to the next
  [graph-sync batch](maintaining.md#graph-sync-batches).

## Library navigation

The root page's "Lean libraries" section links, for `Domains`, `CSLibExt` and
`PhyslibExt`, the hand-written `## Library navigation` section at the end of
`graph/coverage/README.md`. It is code-library navigation, not a
mathematical region: classify an entry by its source module, and label planned
destinations apart from implemented ones. The rest of that file is generated:
keep that exact heading, its three library headings at level three and no
other level-two section, or regeneration refuses, and never edit the counts.

## Cards

A card is a folder that groups a concept or a named result with its statements.
[cards.md](cards.md) holds the rules: the card record, links between cards,
counterparts, and the [move ledger](cards.md#move-ledger), where every move
that retires an address goes. `scripts/graph/cards.py check` must pass.

## What the tools own

Never edit these by hand:

- `## Depends on` and `## Proof depends on` on a linked page:
  `sync_wiki.py lean-facts` writes them from the compiled Lean
  ([Mathlib-credited pages](maintaining.md#mathlib-credited-pages)).
- What `lean-facts` writes into rows at build time: `kind`, `status`, resolved
  Lean links, and the edits that unlink a page whose declaration is gone.
  Committed rows never carry `kind` or `status`: `declarations` and `ids`
  refuse them, and the tests fail on them.
- Build outputs, never committed: the website, `lean-facts` output,
  `site-src/`, `site/`, the dependency dump.
- `scripts/wiki-sync.json` and `graph/atlas.json`
  ([The declarations sync](maintaining.md#the-declarations-sync)), and
  `scripts/mathgraph-map.jsonl` ([The map](maintaining.md#the-map)).

`lean-facts` refuses a checkout whose `graph/` differs from HEAD: run it in
a disposable checkout or worktree, as the `build the wiki` job does. There,
`git restore --source=HEAD --staged --worktree -- graph` resets it.

Every annotation has a unique, permanent `id` (`af_` and 24 hex digits).
`sync_wiki.py declarations` and `sync_wiki.py ids` assign them; a row without
one stops `autoform work`.

The required `check the graph` job runs `autoform check graph`, which fails
on cycles, dangling targets and missing declarations. CI does not run
`autoform audit graph --lean-root .`; reviewers check what it reports
([Wiki and graph PRs](../contributing/reviewing.md#wiki-and-graph-prs)).

## Procedures

### Moving a page

Move it with `autoform move`, which rewrites the links. In the same PR, change
`scripts/taxonomy.json` if the move changes where the taxonomy places the
module or folder (a move into a card inside the topic goes in the move ledger
instead), list the page on its new folder page, and, across subjects, move its
annotation to the new subject's links file. A folder that a placement names
with `"folder"` keeps that name: moving, renaming or deleting it changes the
key in the same PR.

To regroup an overfull folder, use `scripts/graph/regroup_folder.py` (`nest`,
`parts` or `by-module`; `--dry-run` previews, `--help` gives the rest). It
moves the entries, writes the folder pages, the ledger rows and the taxonomy
changes, and runs the checks. Merge its `--base` (`origin/main`) first; run it
once per PR, or name the PR's fragment with `--fragment`. What to group, and
the new folder's title, stay your choice.

### Expanding a node

1. Add the new pages beside the node and list them on the folder page. Move
   the node's prose and sources to them or to the folder page.
2. Delete the node's page and annotation (its `id` is never reused), and add its
   retirement row to the PR's move-ledger fragment,
   `{"statement": "<its id>", "page": "<its path>", "replaced_by": "<new id>"}`
   ([Move ledger](cards.md#move-ledger)). Repoint every link to it to the new
   pages that link needs: `autoform check` fails on one left under
   `## Depends on` or `## Proof depends on`.
3. Give each new page the prerequisites it still needs; order among new
   planned pages goes in their own `## Depends on`.
4. Make a low-level page a `theorem_wanted` or `def_wanted` statement in
   `WantedExt`, with a docstring, only once each statement prerequisite is in
   its Lean statement and each proof prerequisite is proved; until then it
   stays a planned page. Put it in a module whose pages that folder holds, or
   place the new module in `scripts/taxonomy.json` in the same PR.
