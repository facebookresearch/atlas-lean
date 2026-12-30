# Distinct root moduli in odd degree

Let $n\ge1$ be an integer and $P(z)=\sum_{j=0}^{2n+1}a_jz^j$ with $a_j\in\mathbb C\setminus\{0\}$ for every $j$. If

$$|q_k(P)|\ge b_{2n+2}\qquad(2\le k\le 2n+1),$$

then every zero of $P$ is simple, and distinct zeros have distinct absolute values. This sufficient condition uses the threshold for the next even degree.

## Depends on

- [Second quotients of nonzero polynomial coefficients](second-quotients.md)
- [Finite thresholds for the second quotients](finite-thresholds.md)
- [Double root criterion](../../taylor-expansion-and-double-roots/eval-and-derivative-eval-eq-zero-iff.md)

## Proof depends on

- [Normalizing the first two coefficients](normalize.md): the normalization preserves the second quotients and root multiplicities, and rescales all moduli by the same positive factor.
- [Dominant terms on the normalized circles](dominant-circles.md): the odd-degree clause gives strict dominance on each circle even for $|q_j|=b_{2n+2}$. There are no boundary zeros, and the open disk of radius $R_k$ contains $k$ zeros counted with multiplicity, for $1\le k\le 2n$.
- [Nonconstant complex polynomials have a root](../roots-ne-zero-of-nat-degree-pos.md): repeated extraction of a linear factor gives splitting over $\mathbb C$.
- [Sum of the root multiplicities of a split polynomial](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md): the total count is $2n+1$, including the zeros outside the largest disk.

## Sources

- K. Bielenova, H. Nazarenko and A. Vishnyakova, [*A sufficient condition for a complex polynomial to have only simple zeros and an analog of Hutchinson’s theorem for real polynomials*](https://arxiv.org/pdf/2207.08108v1), Math. Inequal. Appl. 26 (2023), 69–82; arXiv:2207.08108v1, §1, Theorem 1.1(ii), p. 3; §2, pp. 7–8.
