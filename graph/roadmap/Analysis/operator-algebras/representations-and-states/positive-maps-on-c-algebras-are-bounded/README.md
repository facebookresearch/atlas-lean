# Positive maps on C⋆-algebras are bounded

For possibly nonunital complex C⋆-algebras $A,B$ with star-compatible partial orders and a positive complex-linear map $T:A→B$, there is a nonnegative real $C$ such that $‖T(a)‖≤C‖a‖$ for every $a∈A$. Positive means that $a\ge0$ implies $T(a)\ge0$; continuity or boundedness of $T$ is not a hypothesis.

## Idea

Positivity first gives control on an order cone. Decomposing general elements into positive parts lets a uniform estimate work on the full algebra.

## Statements

- [A uniform linear bound for a positive map](a-uniform-linear-bound-for-a-positive-map.md) (`PositiveLinearMap.exists_norm_apply_le`)

## In Mathlib

- [A norm estimate for scalar-valued positive maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/PositiveLinearFunctional.lean#L43 "PositiveContinuousLinearMap.norm_map_sq_le_opNorm_mul") (`Analysis/CStarAlgebra/PositiveLinearFunctional`)
