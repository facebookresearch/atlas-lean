# Separated scheme morphisms

A scheme morphism $f:X→Y$ is separated when its diagonal $X→X×_Y X$, the map with both projections equal to the identity of $X$, is a closed immersion: it identifies $X$ with a closed subscheme of the fibre product.

## Idea

The two projections from the fibre product compare two maps to $X$ over $Y$. The diagonal is the place where they agree; separatedness gives that place the structure of a closed subscheme.

## Statements

- [Separated scheme morphisms](statement.md) — `AlgebraicGeometry.IsSeparated`.

## In Mathlib

- [Quasi-separatedness tests quasi-compactness of the diagonal rather than whether it is a closed immersion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/QuasiSeparated.lean#L47 "AlgebraicGeometry.QuasiSeparated")
