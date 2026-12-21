# Angular discrepancy and arc counts of polynomial roots

Let $P(z)=\prod_{j=1}^N(z-\alpha_j)$ be monic of degree $N\ge1$ with $P(0)\ne0$. Include every root according to its multiplicity. Write $u_j=\alpha_j/|\alpha_j|$. For an arc $I$ on the unit circle let $|I|$ be its length in radians and put

$$
N(I;P)=\#\{j:u_j\in I\},\qquad
\mathcal D(P)=\max_I\left|N(I;P)-\frac{N|I|}{2\pi}\right|.
$$

Use circular intervals, allowing either endpoint to be included or excluded. This convention includes singletons, the empty set and the full circle. Membership, including at an endpoint, is tested separately for each index. The count is not divided by $N$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [Argument of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md)

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §1, pp. 1–3, definition before Theorem 2, and the complementary-arc convention in §5, p. 10. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
