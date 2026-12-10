# A scalar annihilator for a polynomial zero divisor in several variables

Let $R$ be a commutative ring with identity and $P=R[X_1,\ldots,X_r]$. Suppose $f\in P$ has a nonzero polynomial annihilator: there is some $g\ne0$ in $P$ with $fg=0$. There exists $c\in R$ with $c\ne0$ for which $cf=0$ in $P$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in finitely many variables over a commutative ring](finite-variable-polynomials.md)
- [Nonzero zero divisors](../../../RingTheory/ideals-and-constructions/zero-divisor-graph/vertex.md), for the nonzero elements satisfying the annihilator condition.

## Proof depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md)
- [A scalar annihilator for a polynomial zero divisor in one variable](mccoy-in-one-variable.md)

## Expansion

The proof uses a substitution $X_i\mapsto Y^{d^{i-1}}$ with $d$ larger than all exponents appearing in the two polynomials, so distinct monomials of each retain distinct exponents (Altman–Kleiman, solution of (3.37)(3′), p. 172).

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (3.37), p. 15; solution (3′), p. 172 (reduction to the one-variable scalar-annihilator theorem).
