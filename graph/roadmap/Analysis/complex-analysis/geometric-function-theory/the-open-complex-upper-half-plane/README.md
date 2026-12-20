# The open complex upper half-plane

A point of the upper half-plane consists of a complex coordinate $z$ and the condition $\operatorname{Im}z>0$. Here $\operatorname{Im}$ is the imaginary-part map on $\mathbb C$. This is a type in Lean’s lowest universe, with the indicated coordinate and positivity proof as its two fields.

## Idea

Horizontal translation can change the real coordinate arbitrarily without changing membership. A vertical displacement can instead take the point across the real axis, which is not included.

## Statements

- [A complex coordinate of strictly positive height](a-complex-coordinate-of-strictly-positive-height.md) (`UpperHalfPlane`)

## In Mathlib

- [Smoothness of the inclusion into the complex plane](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/Manifold.lean#L45 "UpperHalfPlane.contMDiff_coe") (`Mathlib/Analysis/Complex/UpperHalfPlane/Manifold`, `UpperHalfPlane.contMDiff_coe`)
- [The inclusion identifies the half-plane with an open subspace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/Topology.lean#L43 "UpperHalfPlane.isOpenEmbedding_coe") (`Mathlib/Analysis/Complex/UpperHalfPlane/Topology`, `UpperHalfPlane.isOpenEmbedding_coe`)
