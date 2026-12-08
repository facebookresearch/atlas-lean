# Lean and graph pull requests in detail

This page details [Say how a pull request touches the graph](../../CONTRIBUTING.md#say-how-a-pull-request-touches-the-graph) in CONTRIBUTING.md.

## `Place:` lines in detail

Write it as a plain line of the description, as the `Graph:` line is: the
batch reads only the lines that GitHub shows as plain text, none in a code
block, a list, a quotation or a comment. A topic is one line of at most 160
characters with none of ``<>[]{}|`\@#`` and no address (`://`). Its folder is
its title's slug cut at 48 characters, unless a placement of that topic in
`scripts/taxonomy.json` names a folder that exists right in the field with
`"folder"`, as an editor's graph pull request may for a longer title. Give a line
to each new module of the libraries the explorer shows (`MathlibExt`,
`CSLibExt`, `PhyslibExt`, `Domains` and `WantedExt`, not their test
libraries) that no placement covers yet, neither its own nor its folder's,
unless it takes declarations only of modules that `scripts/taxonomy.json` on
`main` already places, by their own entry or their folder's, all in one place:
the batch gives it that place, and a line naming another place would leave it
unplaced, as its moved pages already sit there. Without a
line, the
batch places a module only as the Placement item of
[Lean pull requests and graph pull requests](../../CONTRIBUTING.md#lean-pull-requests-and-graph-pull-requests)
says, often in its subject's `not-yet-classified/` folder, and a module in a
folder that is no subject, one that neither the taxonomy nor
`generate_wiki.LIBRARIES` maps to one, that the batch places no other way
gets no pages at all. The batch reads
the line once the pull request has merged
([Graph-sync batches](../BLUEPRINT.md#graph-sync-batches)), so write it
before then and don't edit the description afterwards: the batch leaves out
every `Place:` line of a description edited after the merge. It also leaves
out, with a note, one for a module whose pages are already outside the topic
it names: moving them is a graph pull request's. Leave
`scripts/taxonomy.json` as it is.

## Why Lean and graph pull requests are split

Why: of the 379 pull requests merged into `main` from 24 November 18:22 to
25 November 17:04 UTC,

- **Conflicts:** 217 (57%) changed both Lean and graph files, and graph files
  are shared: `scripts/taxonomy.json` was in 55% of all the merges,
  `blueprint/links/` in 18%, folder pages in 16% and `scripts/wiki-sync.json`
  in 13%. One rewrite of `scripts/wiki-sync.json`
  ([#8044](https://github.com/facebookresearch/atlas-lean/pull/8044), 110,062
  of its 110,064 lines) or one large pull request
  ([#7617](https://github.com/facebookresearch/atlas-lean/pull/7617), 2,830
  files) made most open pull requests that carried digests conflict, and
  [#7690](https://github.com/facebookresearch/atlas-lean/pull/7690) appended
  317 lines to one folder page. Lean pull requests now share only the
  provenance files, which were in 59% of the merges.
- **Review:** in 167 of those 217 (77%), the graph change was only
  `scripts/taxonomy.json`, placing new modules. A `Place:` line now carries
  that choice, the batch gives a module that takes a placed module's
  declarations its place, and `scripts/graph_batch.py verify` shows that the
  rest of a batch is exactly the sync's output.
- **CI:** little changes, as Blueprint Pages already built the site for only 47
  of those 217; but a Lean pull request that fixes no page needs no graph check
  beyond `check the graph`, and a batch changes no Lean, so its build has
  nothing to rebuild.
- **Throughput:** Lean pull requests merge without waiting on graph work, as
  most of the 125 Lean-only ones already did: 71 added a module that nothing
  placed, with no page.

Linked pages stay with the Lean: the batch never changes what an existing
statement page states, so a linked page whose declaration a Lean pull request
restates would keep the old statement until someone fixed it by hand. That pull
request's author and reviewers know best what changed, and a statement page is
not one of the shared files above, so the fix goes in the same pull request,
with the page's item on its folder page when the fix changes its title.
