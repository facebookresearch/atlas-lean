# Functor preserving finite limits

A functor $F:\mathcal C\to\mathcal D$ **preserves finite limits** if, for every finite category
$J$ in `Type`, it preserves all limits of shape $J$.

Preservation means that $F$ sends each limiting cone of a $J$-shaped diagram in $\mathcal C$ to
a limiting cone in $\mathcal D$. It does not assume that either category has finite limits.
Mathlib transfers the property to equivalent finite indexing categories in other universes.

## Sources

- Mathlib, [`CategoryTheory.Limits.PreservesFiniteLimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Finite.lean#L43 "CategoryTheory.Limits.PreservesFiniteLimits"),
  `Mathlib.CategoryTheory.Limits.Preserves.Finite`, at the pinned revision; lines 51–54 give
  the universe transfer.
