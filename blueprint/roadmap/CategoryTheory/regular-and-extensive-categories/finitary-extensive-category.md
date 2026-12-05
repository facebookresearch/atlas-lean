# Finitary extensive category

A category $\mathcal C$ is **finitary extensive** if it has finite coproducts, pullbacks along
binary coproduct injections, and every colimiting binary coproduct cofan is a van Kampen colimit.

The van Kampen condition makes the binary coproduct universal under pullback and recovers such a
coproduct from compatible pullback data. No terminal object, finite limits or cartesian closure is
part of the definition. Mathlib proves consequences including strict initial objects and disjoint,
monic coproduct injections from these hypotheses.

## Sources

- Mathlib, [`CategoryTheory.FinitaryExtensive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Extensive.lean#L87 "CategoryTheory.FinitaryExtensive"),
  `Mathlib.CategoryTheory.Extensive`, at the pinned revision.
