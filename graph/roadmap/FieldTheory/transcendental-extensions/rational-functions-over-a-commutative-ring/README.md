# Rational functions over a commutative ring

For a commutative ring $R$ with identity, a rational function in $X$ over $R$ is an element of the total ring of fractions of $R[X]$. Its denominators are polynomials that are not zero divisors.

## Idea

Think of a denominator as something one must be able to cancel. The regularity test asks whether multiplying by it can erase a nonzero polynomial.

## Statements

- [Polynomial fractions with regular denominators](total-fractions.md) — `RatFunc`.

## In Mathlib

- [Equality by cross multiplication for nonzero denominators over a domain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Defs.lean#L170 "RatFunc.mk_eq_mk")
