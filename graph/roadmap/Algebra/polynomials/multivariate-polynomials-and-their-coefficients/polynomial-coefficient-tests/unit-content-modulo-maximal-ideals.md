# Testing the coefficient ideal by reduction modulo maximal ideals

Let $R$ be a commutative ring with identity and $f\in R[X_1,\ldots,X_r]$. For a maximal ideal $\mathfrak m$ of $R$, denote by $\overline f_{\mathfrak m}$ the polynomial over $R/\mathfrak m$ obtained by reducing each coefficient. The coefficients of $f$ generate $R$ if and only if $\overline f_{\mathfrak m}$ is not the zero polynomial for every maximal ideal $\mathfrak m$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../rings-and-fields/commutative-ring-with-identity.md)
- [Multivariate polynomials over a commutative semiring](polynomials-with-an-arbitrary-variable-set.md)
- [Primitive polynomials in the unit-ideal sense](coefficients-generating-the-unit-ideal.md)
- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/quotient-ring.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../../../../RingTheory/commutative-rings/maximal-ideal-field.md)

## Proof depends on

- [Ideal of a ring](../../../../RingTheory/commutative-rings/ideal.md)
- [Zorn's lemma](../../../../Order/ordered-sets/zorns-lemma.md)

## Expansion

The residue test uses containment of each proper ideal in a maximal ideal (Altman–Kleiman, Theorem (2.30), p. 10).

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, solution of Exercise (3.36)(4), p. 172 (the reduction test), and the final sentence of the solution of (3.37)(4′), p. 172, applying that proof with several variables; Theorem (2.30), p. 10.
