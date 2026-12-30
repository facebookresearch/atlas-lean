# Partial fractions for two coprime factors

Let $K$ be a field and let $N,D_1,D_2\in K[t]$ with $D_1\ne0$ and $D_2\ne0$, where $D_1$ and $D_2$ are coprime. Then there are unique polynomials $P,U,V\in K[t]$ with

$$
\frac{N}{D_1D_2}=P+\frac{U}{D_1}+\frac{V}{D_2}
$$

in the field of rational functions $K(t)$ such that $U=0$ or $\deg U<\deg D_1$, and $V=0$ or $\deg V<\deg D_2$.

The factors need not be monic or irreducible, and the degree of $N$ is arbitrary.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Bézout’s identity for a greatest common divisor](../../../RingTheory/factorization-domains/euclidean-domains/bezout.md)
- [Degree gives Euclidean division over a field](../univariate-polynomial-arithmetic/euclidean-division-over-a-field.md)
- [Natural degree of a product](../univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md), for the fact that a nonzero multiple of $D$ has degree at least $\deg D$ (`Polynomial.degree_le_of_dvd` in Mathlib)
- The degree of a difference is at most the larger of the two degrees (`Polynomial.degree_sub_le` in Mathlib), for the uniqueness

## Related results

- [Partial fractions in an algebra where the factors are invertible](partial-fractions-in-an-algebra.md) gives the existence for powers of several monic factors over a commutative ring, without uniqueness.

## Expansion

First compare the statement with Xin, Lemma 2-4.4, which has several pairwise coprime factors. A good expansion proves existence from Bézout's identity and two divisions with remainder, and uniqueness by comparing degrees.

## Sources

- Guoce Xin, [*The Ring of Malcev-Neumann Series and the Residue Theorem*](https://arxiv.org/pdf/math/0405133v1), Ph.D. dissertation, Brandeis University, May 2004, §2-4, Lemma 2-4.4, p. 74.
