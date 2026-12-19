# A Weierstrass model with prescribed j-invariant

Let $F$ be a field with decidable equality, so that equality of two elements can be tested, and let $j∈F$. The Weierstrass model selected by the prescribed-invariant construction at $j$ has elliptic $j$-invariant exactly $j$.

## Idea

The construction treats the special invariants separately so that the model still works in small characteristic. The theorem concerns the invariant of that selected model, not uniqueness over the field.

## Statements

- [Realising a given j-invariant over the base field](realising-a-given-j-invariant-over-the-base-fiel.md) — `WeierstrassCurve.ofJ_j`.

## In Mathlib

- [Over a separably closed field, elliptic Weierstrass models with equal j-invariant differ by a change of variables](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/IsomOfJ.lean#L329 "WeierstrassCurve.exists_variableChange_of_j_eq")
