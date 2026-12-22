# Lifting compatible points to a fibre product

Let $f:X→S$ and $g:Y→S$ be morphisms of schemes. Whenever $x∈X$ and $y∈Y$ have the same image in $S$, there is a point of $X×_S Y$ whose projections are $x$ and $y$.

## Idea

The result is existence, not uniqueness. Matching the underlying points is necessary, but a point of the scheme fibre product can also record residue-field information.

## Statements

- [Lifting compatible points to a fibre product](statement.md) — `AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback`.

## In Mathlib

- [Fibre products exist for every pair of scheme maps with common target](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Pullbacks.lean#L481 "AlgebraicGeometry.Scheme.Pullback.instHasPullbacks")
