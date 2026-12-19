# Schemes as locally affine spaces

A scheme is a locally ringed space $X$ in which every point has an open neighbourhood isomorphic as a locally ringed space to the spectrum of some commutative ring. A locally ringed space is a space with a sheaf of rings whose stalk at each point is a local ring.

## Idea

An affine chart records functions as elements of a ring. The structure sheaf and its restrictions say how those functions agree on overlaps.

## Statements

- [Schemes as locally affine spaces](statement.md) — `AlgebraicGeometry.Scheme`.

## In Mathlib

- [A scheme over a base comes with its structure map to that base](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Over.lean#L35 "AlgebraicGeometry.Scheme.Over")
- [An open subset inherits a scheme structure by restricting the structure sheaf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Restrict.lean#L45 "AlgebraicGeometry.Scheme.Opens.toScheme")
