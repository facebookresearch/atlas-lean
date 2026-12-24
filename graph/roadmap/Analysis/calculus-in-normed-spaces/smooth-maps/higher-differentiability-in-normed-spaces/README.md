# Higher differentiability in normed spaces

For normed spaces over a nontrivially normed field, a map has regularity of finite order $n$, or infinite order, if it admits a family of continuous multilinear coefficients through that order: the degree-zero term gives the function, each next term gives the derivative of the preceding one, and for each degree through the specified order the coefficient depends continuously on the base point. At infinite order this continuity is required in every finite degree. At analytic order the family must exist through all finite orders and each coefficient function must be analytic near every point.

## Idea

This criterion asks for derivatives that fit together as the base point moves, not just a sequence of higher derivatives evaluated at one point.

## Statements

- [The successive derivative criterion](the-successive-derivative-criterion.md) (`ContDiff`)
- [Regularity under linear precomposition](regularity-under-linear-precomposition.md): precomposition by a continuous linear map preserves the regularity order.

## In Mathlib

- [All positive-order derivatives of a constant vanish](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Basic.lean#L38 "iteratedFDerivWithin_succ_const") (`ContDiff/Basic`)
- [Testing higher regularity using the one-variable derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Deriv.lean#L92 "contDiff_succ_iff_deriv") (`ContDiff/Deriv`)
- [Obtaining a strict derivative from positive-order regularity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/RCLike.lean#L79 "ContDiff.hasStrictFDerivAt") (`ContDiff/RCLike`)
- [Testing finite-dimensional operator-valued functions by evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/FiniteDimension.lean#L54 "contDiff_clm_apply_iff") (`ContDiff/FiniteDimension`)
