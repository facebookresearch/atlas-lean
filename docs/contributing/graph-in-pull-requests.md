# Lean and graph pull requests in detail

## The `Graph:` line

- Name every planned page the pull request proves, fixes or extends, compound
  pages included (those that only several declarations state together). The
  batch links a planned page only when a merged pull request's `Graph:` line
  names it. Otherwise a declaration that states it gets a second page, and the
  batch leaves a compound page to an editor.
- The batch reads only the description of the pull request whose merge brings
  a declaration or module into `main`. In a stack, that pull request carries
  the others' article ids and `Place:` lines; drop the article ids of any that
  merged into `main` before it, as the batch links no planned page that two
  merged pull requests name.
- The batch leaves out the `Graph:` line of a description edited after the
  merge, as it does its `Place:` lines.

## `Place:` lines

```text
Place: MathlibExt/Algebra/Ring/Idempotents -> Algebra/rings-and-fields
```

- The module is its name written as a path, without `library/` and without
  `.lean` (`MathlibExt/Algebra/Ring/Idempotents` for
  `library/MathlibExt/Algebra/Ring/Idempotents.lean`); the field is a field or
  subfield of `scripts/taxonomy.json`.
- The batch reads only lines that GitHub shows as plain text. It drops every
  `Place:` line of a description edited after the merge, and, with a note, a
  line for a module whose pages already sit outside the topic it names:
  moving them is a graph pull request's job.
- A topic is one line of at most 160 characters, with none of ``<>[]{}|`\@#``
  and no `://`. Its folder is its title's slug cut at 48 characters, unless a
  placement of that topic in `scripts/taxonomy.json` names an existing folder
  of the field with `"folder"`.
- A module that takes declarations only of modules placed in one place gets
  that place; a line naming another place would leave it unplaced.
- Without a line, the batch leaves a module in its subject's
  `not-yet-classified/` folder for an editor to place. A module in a folder
  that maps to no subject (in neither the taxonomy nor
  `generate_wiki.LIBRARIES`) gets pages only from a `Place:` line in its own
  pull request; placed later, it needs a sync over the whole project.

## Changed declarations

- **Docstring credit** is limited where the source does not cover a clause:
  "derived here" for a clause the Lean proves or, in a wanted statement,
  "The source does not prove …". The batch makes the page from the docstring,
  and no later review compares the two.
- **Renamed, moved or removed:** a link that is only a reference may be
  removed instead. `check the graph` fails on a link to a missing declaration,
  but a `held` marker or `duplicates` entry left naming one shows only in
  `graph sync`, and it stops every batch until fixed. A Lean or Mathlib bump
  updates the row of each Mathlib-credited page whose declaration it moves
  ([Mathlib-credited pages](../graph/maintaining.md#mathlib-credited-pages)).
- **Restated,** or a link pointed at a successor that states something else:
  fix the page as [Writing pages](../graph/rules.md#writing-pages) says for a
  linked page, so that its statement states exactly what the declaration
  states and its sources' further claims move to `## Remarks`. Leave the
  docstring digest to the batch.
- **Unlinked:** the graph pull request that unlinks a page also writes the
  prerequisites the page then needs as a planned page.
- **Changed docstring, unchanged statement:** the batch records the new
  digest.

## Graph PRs in detail

- Unlinking a page is never a Lean pull request's coupled edit: it makes a
  graph pull request.
- A pull request whose only wiki changes are what `scripts/graph/sync_wiki.py
  declarations` writes for its own declarations, as `graph sync` reports,
  needs no issue for them. Any other wiki change, a new place in
  `scripts/taxonomy.json` included, makes it a graph PR in full.
- A new push dismisses earlier approvals.
- Pull requests opened before Lean and graph pull requests were split may
  land with the graph files they carry.
