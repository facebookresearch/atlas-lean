# Directional derivatives

Let $K$ be a nontrivially normed field, $E$ a $K$-module and $F$ a normed $K$-space. A map $f:E→F$ has directional derivative $w$ at $x$ along $v$ when the one-variable map $t↦f(x+tv)$ has derivative $w$ at $t=0$.

## Idea

The direction selects a line through the input. Only the values on that line enter the definition; no topology on the full domain module is required.

## Statements

- [The derivative along an affine line](the-derivative-along-an-affine-line.md) (`HasLineDerivAt`)

## In Mathlib

- [Polarisation gives the directional derivative of a quadratic map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/LineDeriv/QuadraticMap.lean#L30 "QuadraticMap.hasLineDerivAt") (`LineDeriv/QuadraticMap`)
