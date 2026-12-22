# Divisor of a meromorphic map

Let $K$ be a nontrivially normed field, $E$ a normed $K$-space and $f:K\to E$. For a subset $U\subseteq K$, the divisor of $f$ on $U$ is an integer function whose nonzero values form a locally finite set within $U$ (each point of $U$ has a neighbourhood meeting only finitely many of them). At $z\in U$ it takes the finite meromorphic order of $f$ at $z$ if $f$ is meromorphic throughout $U$ and that order is finite. Its value is zero in every other case.

## Idea

For a rational function, a numerator factor contributes a positive multiplicity and a denominator factor contributes a negative one. Common factors cancel before the divisor sees them.

## Statements

- [An integer multiplicity at each point](an-integer-multiplicity-at-each-point.md) (`MeromorphicOn.divisor`)

## In Mathlib

- [Realising a finite divisor by a product of integral powers of linear factors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/FactorizedRational.lean#L177 "Function.FactorizedRational.divisor") (`Mathlib/Analysis/Meromorphic/FactorizedRational`, `Function.FactorizedRational.divisor`)
- [Computing the local order from an analytic representative after clearing a pole](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L50 "meromorphicOrderAt") (`Mathlib/Analysis/Meromorphic/Order`, `meromorphicOrderAt`)
