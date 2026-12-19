# Continuously polynomial maps

Let $E,F$ be normed spaces over a nontrivially normed field $K$. A map $f:E→F$ is continuously polynomial at $x$ if there are a multilinear power series representing $f$ on some positive-radius ball about $x$ and a natural number $N$ such that its coefficient is zero in every degree $n≥N$. As for any such representation, the ball radius is at most the radius of the series.

## Idea

The cutoff applies to the multilinear coefficients themselves. On that ball one needs only finitely many terms, although a different ball can use different coefficients.

## Statements

- [A finite local multilinear expansion](a-finite-local-multilinear-expansion.md) (`CPolynomialAt`)

## In Mathlib

- [Adding finite expansions uses the larger of their two degree cutoffs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/CPolynomial.lean#L52 "HasFiniteFPowerSeriesOnBall.add") (`Analytic/CPolynomial`)
- [Polynomial evaluation preserves analyticity at a point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Polynomial.lean#L36 "AnalyticAt.aeval_polynomial") (`Analytic/Polynomial`)
