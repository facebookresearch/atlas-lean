# Algebraic independence on a set of indices

A family in a commutative algebra is algebraically independent over the coefficient ring on a chosen set of indices if polynomial evaluation on that restricted family is injective.

## Idea

For a pair $(x_1,x_2)$ restricted to the index set $\{2\}$, a test polynomial may involve $x_2$ but not $x_1$.

## Statements

- [Testing independence on a subfamily](independence-on-indices.md) — `AlgebraicIndepOn`.

## In Mathlib

- [Restriction to a smaller index set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Defs.lean#L116 "AlgebraicIndepOn.mono")
