# Scalar actions through the categorical center

For a ring $R$ and an $R$-linear preadditive category $C$, scalar multiplication defines a unital ring homomorphism from $R$ to the ring of natural endomorphisms of the identity functor of $C$. Its value at $r$ has component $r\,\mathrm{id}_X$ at each object $X$, the scalar multiple of its identity arrow.

## Idea

Naturality expresses that scaling commutes with every arrow. A collection of unrelated endomorphisms on the objects would not give a central action.

## Statements

- [Scalar actions through the categorical center: definition](statement.md) — `CategoryTheory.Linear.toCatCenter`.

## In Mathlib

- [Evaluating a central integer power of minus one (`app_neg_one_zpow`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Center/NegOnePow.lean#L25 "CategoryTheory.CatCenter.app_neg_one_zpow")
- [Evaluating a sum of central endomorphisms (`app_add`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Center/Preadditive.lean#L30 "CategoryTheory.CatCenter.app_add")
