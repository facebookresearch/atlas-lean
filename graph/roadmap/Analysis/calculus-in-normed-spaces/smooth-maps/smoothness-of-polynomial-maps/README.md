# Smoothness of polynomial maps

Let $E,F$ be normed spaces over a nontrivially normed field $K$. If $f:E→F$ is continuously polynomial at each point of $S⊆E$ (it is locally given by a finite series of continuous multilinear terms), then $f$ is $C^n$ on $S$ for every order $n$, including infinite and analytic order.

## Idea

Only finitely many degrees contribute locally. Repeated differentiation of those terms therefore poses no convergence question.

## Statements

- [Locally polynomial maps have all differentiability orders](locally-polynomial-maps-have-all-differentiabili.md) (`CPolynomialOn.contDiffOn`)

## In Mathlib

- [All orders of regularity for polynomial evaluation over a scalar algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/ContDiff/Polynomial.lean#L22 "Polynomial.contDiff_aeval") (`ContDiff/Polynomial`)
