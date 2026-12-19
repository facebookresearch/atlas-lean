# Frobenius powers as variable substitutions

Let $K$ be a finite field of cardinality $q$ and let $I$ be any index set. For every $f\in K[X_i\mid i\in I]$, substituting $X_i^q$ for each $X_i$ and leaving the coefficients fixed gives the polynomial $f^q$. This is a polynomial identity, not just equality of the functions obtained by evaluation.

## Idea

On the substitution side, the change is easy to picture on a monomial: each variable's exponent is scaled, while the coefficient is left alone.

## Statements

- [Substituting a power for every variable](substituting-a-power-for-every-variable.md) — `FiniteField.MvPolynomial.expand_card`.
