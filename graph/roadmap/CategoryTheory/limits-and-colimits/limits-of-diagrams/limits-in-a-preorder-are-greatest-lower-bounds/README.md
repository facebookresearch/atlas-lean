# Limits in a preorder are greatest lower bounds

For a functor F from a category J to a preorder viewed as a category, F has a limit if and only if the range of its object map has a greatest lower bound.

## Idea

A cone in a preorder is just a lower bound: its legs are the inequalities. Factorisation of every other cone says that every other lower bound lies below this one.

## Statements

- [The greatest lower bound test for a limit](the-greatest-lower-bound-test-for-a-limit.md) — `Preorder.hasLimit_iff_hasGLB`.

## In Mathlib

- [Finite limits as finite infima — `CategoryTheory.Limits.CompleteLattice.finite_limit_eq_finset_univ_inf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Lattice.lean#L64 "CategoryTheory.Limits.CompleteLattice.finite_limit_eq_finset_univ_inf")
- [Preservation of finite limits by lattice maps — `CategoryTheory.Limits.CompleteLattice.preservesLimit_finite_toFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Lattice.lean#L38 "CategoryTheory.Limits.CompleteLattice.preservesLimit_finite_toFunctor")
