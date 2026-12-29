# Derivatives of functions of one variable

Let $K$ be a nontrivially normed field and $F$ a topological space with an additive commutative group and a $K$-module structure with continuous scalar multiplication. A function $f:K→F$ has derivative $v$ at $x$ if the continuous linear map $h↦h\cdot v$ is a Fréchet derivative of $f$ at $x$.

## Idea

The source is the field itself, so a linear approximation is determined by where it sends the scalar one. The derivative vector records that single value.

## Statements

- [A derivative vector at a point](a-derivative-vector-at-a-point.md) (`HasDerivAt`)
- [A derivative vector within a set](derivative-vector-within-a-set.md) (`HasDerivWithinAt`)
- [Chain rule for the logarithmic derivative of a composition](logarithmic-derivative-of-a-composition.md)

## In Mathlib

- [The derivative vanishes off the topological support](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Support.lean#L42 "HasDerivAt.of_notMem_tsupport") (`Deriv/Support`)
