# Self-inversive polynomials

Let $P(z)=\sum_{k=0}^n a_k z^k$ be a complex polynomial of degree $n\ge1$. It is **self-inversive** if there is a single complex number $\omega$, with $|\omega|=1$, such that

$$P(z)=\omega z^n\overline{P(1/\overline z)}\qquad(z\ne0).$$

In coefficient form the condition is $a_{n-k}=\omega\overline{a_k}$ for every $0\le k\le n$. It uses both reversal and conjugation, with the same factor $\omega$ throughout.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

None; this is a definition.

## Expansion

Identify the conjugated reversal with the reversed conjugate coefficient list in Vieira, (1.2)–(1.3), p. 1.

## Related results

- [Reversing the coefficients of a polynomial](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/coefficient-reversal.md)

## Sources

- R. S. Vieira, [*On the number of roots of self-inversive polynomials on the complex unit circle*](https://arxiv.org/pdf/1504.00615v2), Ramanujan J. 42 (2017), 363–369; arXiv:1504.00615v2, (1.1)–(1.3), p. 1.
