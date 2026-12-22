# Derivatives as limits of divided differences

Let $f:K→E$ take values in a normed space over a nontrivially normed field $K$. $f$ has derivative $v$ at $x$ if and only if $(y-x)^{-1}\mathbin{\cdot}(f(y)-f(x))$ tends to $v$ as $y$ tends to $x$ with $y≠x$.

## Idea

At unequal inputs one can divide the increment by the scalar displacement. Removing the base point from the limit keeps this quotient independent of any convention for division by zero.

## Statements

- [The punctured slope criterion](the-punctured-slope-criterion.md) (`hasDerivAt_iff_tendsto_slope`)

## In Mathlib

- [Extending the divided difference to its base point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/DSlope.lean#L41 "dslope") (`DSlope`)
