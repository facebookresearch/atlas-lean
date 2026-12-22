# Monic polynomials of fixed degree

Let $p$ be a polynomial over a semiring and $n$ a natural number. The natural degree of $p$ is its largest exponent with nonzero coefficient, with value $0$ for the zero polynomial. The polynomial is monic of degree $n$ if its natural degree equals $n$ and the coefficient at that exponent is $1$.

## Idea

Over the integers, both $2X+1$ and $X+2$ have degree one, but only the latter is monic. A bound on the exponent does not determine the leading coefficient.

## Statements

- [Monic polynomials of fixed degree](statement.md) — `Polynomial.IsMonicOfDegree`.
- [Monicity and degree of a right factor](monic-right-factor.md)
- [A power of the variable plus lower-degree terms is monic](monic-sum-of-a-power-and-lower-terms.md) (`Polynomial.monic_X_pow_add`)
- [Testing irreducibility by monic divisors up to half the degree](monic-divisors-up-to-half-the-degree.md) (`Polynomial.Monic.irreducible_iff_lt_natDegree_lt`).

## In Mathlib

- [Mapping monic polynomials along a coefficient homomorphism — `Polynomial.Monic.map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Monic.lean#L58 "Polynomial.Monic.map")
