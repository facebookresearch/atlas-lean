# Cohn’s disk count for the reflected derivative

Let $P(z)=\sum_{k=0}^n a_kz^k$ be a self-inversive complex polynomial of degree $n\ge1$. From its derivative form the polynomial

$$Q(z)=\sum_{k=1}^n k\,\overline{a_k}\,z^{n-k}.$$

For $z\ne0$ this is $z^{n-1}\overline{P'(1/\overline z)}$. The number of zeros of $P$ in the **open** unit disk equals the number of zeros of $Q$ there, counting multiplicities. This does not count zeros on the boundary.

## Depends on

- [Self-inversive polynomials](self-inversive.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

The cited passage recalls the result without proving it.

## Expansion

The missing input is Cohn’s equality of the two open-disk counts, recalled in Vieira at (1.7), p. 2.

## Related results

- [Reversing the coefficients of a polynomial](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/coefficient-reversal.md)

## Sources

- R. S. Vieira, [*On the number of roots of self-inversive polynomials on the complex unit circle*](https://arxiv.org/pdf/1504.00615v2), Ramanujan J. 42 (2017), 363–369; arXiv:1504.00615v2, Cohn’s theorem as **recalled in** Vieira, p. 2, (1.7)–(1.8); Vieira uses this comparison in the proof following (1.16), p. 3.
