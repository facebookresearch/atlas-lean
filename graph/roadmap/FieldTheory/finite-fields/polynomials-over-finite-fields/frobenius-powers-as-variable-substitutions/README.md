# Frobenius powers as variable substitutions

Let $K$ be a finite field of cardinality $q$ and let $I$ be any index set. For every $f\in K[X_i\mid i\in I]$, substituting $X_i^q$ for each $X_i$ and leaving the coefficients fixed gives the polynomial $f^q$. This is a polynomial identity, not just equality of the functions obtained by evaluation.

## Idea

Raising a monomial to the $q$th power multiplies each variable’s exponent by $q$ but leaves its coefficient unchanged, since $a^q=a$ in $K$. The [iterated Frobenius map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Expand.lean#L43 "FiniteField.MvPolynomial.expand_card") preserves sums, so the same calculation works term by term for any polynomial.

## Statements

- [Substituting a power for every variable](substituting-a-power-for-every-variable.md) — `FiniteField.MvPolynomial.expand_card`.
