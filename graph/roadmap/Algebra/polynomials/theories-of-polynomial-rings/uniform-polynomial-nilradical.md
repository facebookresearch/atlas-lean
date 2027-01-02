# The nilradical of a polynomial ring is uniformly definable

Let $R$ be a commutative ring with identity, $X$ a nonempty set of indeterminates, and $S=R[X]$ the ring of polynomials of finite monomial support. The nilradical of $S$, consisting of the elements $f$ for which $f^n=0$ for some integer $n\ge 1$, is defined in $S$ by the same parameter-free formula for every such $R$ and $X$:

$$
\forall g\,\exists h\;((1+fg)h=1).
$$

Both quantifiers range over $S$, and the formula uses only the ring language $(0,1,+,\cdot)$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

- [Reduction modulo the nilradical commutes with forming polynomial rings](polynomial-ring-reduction.md)
- [Invertibility of a polynomial from its constant and nonconstant coefficients](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/unit-test-by-coefficients.md)

## Sources

- Marco Barone, Nicolás Caro-Montoya and Eudes Naziazeno, Undecidability of indecomposable polynomial rings, Archive for Mathematical Logic 64 (2025), 185–203, doi:10.1007/s00153-024-00936-3; arXiv:2304.02165v2, Proposition 3.5(c), pp. 14–15.
