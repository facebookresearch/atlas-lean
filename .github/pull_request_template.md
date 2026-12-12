## Summary

<!-- Describe the mathematical or infrastructure change and its scope. -->

<!--
One `Graph:` line: the article ids (`af_…`) of the
pages this pull request proves, fixes or extends, naming every planned page it
proves, fixes or extends, compound ones included, plus `new` when it adds
declarations that get pages (the next graph-sync batch writes them for a Lean
pull request), or `none` when it changes nothing the graph shows (`batch` on a
graph-sync batch). In a stack, the pull request whose merge into `main` brings
in the work of others carries their lines; drop the article ids of any that
merged into `main` before it. Each new module of MathlibExt, CSLibExt,
PhyslibExt, Domains or WantedExt that no placement covers yet, neither its own
nor its folder's, gets a `Place: <module> -> <field>` line, outside this comment
and before the merge, unless it takes declarations only of modules that
`scripts/taxonomy.json` on `main` already places, by their own entry or their
folder's, all in one place. A Lean pull request fixes by hand each linked page
whose declaration's statement it changes, or whose link it points at a successor
that states something else, and the page's item on its folder page when the fix
changes its title. docs/contributing/working.md ("Say how a pull request touches
the graph") gives the details. Name each ready task it takes on a `Tasks: af_…`
line; a claim's draft comes from the task's claim branch, `claim/af_…`
(docs/contributing/picking-work.md, "Claim the work you start").
-->
Graph:

## Validation

- [ ] I ran `scripts/check.sh` from the repository root.

## MathlibExt

- [ ] New reusable mathematics is in `MathlibExt`, with tests or diagnostics in
      `MathlibExtTest`.
- [ ] Changed `MathlibExt` code contains no proof holes, custom axioms,
      `native_decide`, or imports from another project library.
- [ ] This pull request does not change `MathlibExt`, or the items above are
      complete.

## CSLibExt

- [ ] New reusable computer-science developments are in `CSLibExt`, with tests
      or diagnostics in `CSLibExtTest`.
- [ ] Changed `CSLibExt` code contains no proof holes, custom axioms,
      `native_decide`, or imports from `PhyslibExt`, `Domains`, `WantedExt`, or any test
      library.
- [ ] This pull request does not change `CSLibExt`, or the items above are
      complete.

## PhyslibExt

- [ ] New reusable physics developments extend upstream Physlib, with tests
      or diagnostics in `PhyslibExtTest`.
- [ ] Changed `PhyslibExt` code follows Physlib's conventions and contains no
      proof holes, custom axioms, `native_decide`, or imports from `Domains`, `WantedExt`
      or any test library.
- [ ] This pull request does not change `PhyslibExt`, or the items above are
      complete.

## Domains and DomainsTest

- [ ] Domain-specific models live in `Domains` and their tests in `DomainsTest`.
      The foundation libraries do not import these libraries.

## WantedExt

- [ ] Deferred results use direct `theorem_wanted` or `def_wanted`
      declarations and directly import `Batteries.Util.ProofWanted`.
- [ ] Changed `WantedExt` code contains no proof holes, custom axioms, or
      `native_decide`.
- [ ] This pull request does not change `WantedExt`, or the items above are
      complete.

## MathlibExtTest

- [ ] Changed tests and diagnostics contain no proof holes or custom axioms.
- [ ] This pull request does not change `MathlibExtTest`, or the item above is
      complete.

## CSLibExtTest

- [ ] Changed tests and diagnostics contain no proof holes or custom axioms.
- [ ] This pull request does not change `CSLibExtTest`, or the item above is
      complete.

## PhyslibExtTest

- [ ] Changed tests and diagnostics contain no proof holes or custom axioms.
- [ ] This pull request does not change `PhyslibExtTest`, or the item above is
      complete.
