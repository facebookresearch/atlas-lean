# Norm of a continuous affine map

For a continuous affine map $f:V→W$ between seminormed spaces over a nontrivially normed field, write $K$ for the scalar field (some nonzero scalar has norm different from one). Its norm is $\max(‖f(0)‖,‖A‖)$, where $A$ is its continuous linear part and the latter norm is the operator norm.

## Idea

A constant map and a linear map occupy opposite ends of the decomposition. The maximum controls the two components without discarding the constant term.

## Statements

- [Taking the larger of the translation and linear norms](taking-the-larger-of-the-translation-and-linear.md) (`ContinuousAffineMap.norm_def`)

## In Mathlib

- [Distances under affine rescaling about a centre](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Affine/AddTorsor.lean#L42 "dist_homothety") (`Analysis/Normed/Affine/AddTorsor`)
- [Continuity of a barycentric affine coordinate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Affine/AddTorsorBases.lean#L45 "continuous_barycentric_coord") (`Analysis/Normed/Affine/AddTorsorBases`)
