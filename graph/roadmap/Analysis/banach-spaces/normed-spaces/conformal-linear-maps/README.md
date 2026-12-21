# Conformal linear maps

A continuous linear map between seminormed spaces over a normed field is conformal if it is a nonzero scalar multiple of the continuous linear map underlying a linear isometry. The isometry is not required to be onto. The isometry here is a linear map preserving each vector’s seminorm; no point separation is assumed.

## Idea

There is a single scale shared by all directions. After removing it, lengths agree with those in the original space.

## Statements

- [A scalar multiple of a linear isometry](a-scalar-multiple-of-a-linear-isometry.md) (`IsConformalMap`)

## In Mathlib

- [The inner product criterion for a real conformal linear map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/ConformalLinearMap.lean#L34 "isConformalMap_iff") (`Analysis/InnerProductSpace/ConformalLinearMap`)
