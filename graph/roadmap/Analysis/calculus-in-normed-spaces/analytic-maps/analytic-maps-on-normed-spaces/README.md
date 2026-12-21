# Analytic maps on normed spaces

Let $E,F$ be normed spaces over a nontrivially normed field $K$. A function $f:E→F$ is analytic at $x$ if there are continuous multilinear coefficients $p_n$ and a positive radius $r$ at most their radius of convergence such that for each $‖h‖<r$ the series with terms $p_n(h,…,h)$ sums to $f(x+h)$.

## Idea

The coefficients must reproduce the function throughout a ball, not merely approximate its increments to arbitrarily high finite order at the centre.

## Statements

- [A convergent local multilinear expansion](a-convergent-local-multilinear-expansion.md) (`AnalyticAt`)

## In Mathlib

- [Constant functions have a local expansion with only a degree-zero term](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Constructions.lean#L55 "analyticAt_const") (`Analytic/Constructions`)
- [Forgetting an ℓᵖ norm on a pair gives an analytic map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/WithLp.lean#L26 "WithLp.analyticOn_ofLp") (`Analytic/WithLp`)
- [On an open set, relative and neighbourhood analyticity agree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Within.lean#L83 "IsOpen.analyticOn_iff_analyticOnNhd") (`Analytic/Within`)
