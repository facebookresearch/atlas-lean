# Dominant terms on the normalized circles

Let $Q(z)=\sum_{j=0}^{m}a_j z^j$ have complex nonzero coefficients, with $a_0=a_1=1$. Write $q_j=q_j(Q)$. For an integer $n\ge1$ impose the condition corresponding to its degree:

- $m=2n$: $|q_j|>b_{2n}$ for every $2\le j\le m$;
- $m=2n+1$: $|q_j|\ge b_{2n+2}$ for every $2\le j\le m$.

For $1\le k<m$ take the radius

$$R_k=\left(\prod_{j=2}^{k}|q_j|\right)\sqrt{|q_{k+1}|},$$

where the empty product is one. On $|z|=R_k$ the term $a_k z^k$ has modulus strictly greater than the sum of the moduli of the lower and upper partial polynomials:

$$|a_k z^k|>\left|\sum_{j<k}a_jz^j\right|+\left|\sum_{j=k+1}^m a_jz^j\right|.$$

Consequently $Q$ has exactly $k$ zeros in the open disk $|z|<R_k$, counted with multiplicity.

## Depends on

- [Second quotients of nonzero polynomial coefficients](second-quotients.md), for the numbers $q_j(Q)$.
- [Normalizing the first two coefficients](normalize.md)
- [Finite thresholds for the second quotients](finite-thresholds.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The multiset of polynomial roots in the coefficient domain](../../polynomial-root-multiset.md), for zeros counted with multiplicity.

## Proof depends on

- [Normalizing the first two coefficients](normalize.md)
- [Finite thresholds for the second quotients](finite-thresholds.md)
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [A dominating monomial determines the root count in the unit disk](../../l1-norm-and-root-bounds-for-polynomials/pellet-tests-and-graeffe-root-squaring/dominating-monomial-unit-disk-count.md), for the number of zeros of $Q(R_kX)$ in the open unit disk.
- [The multiset of roots after scaling by a unit](../../../polynomials/univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/multiset-of-roots.md), for the zeros of $Q(R_kX)$ and their multiplicities.

## Sources

- K. Bielenova, H. Nazarenko and A. Vishnyakova, [*A sufficient condition for a complex polynomial to have only simple zeros and an analog of Hutchinson’s theorem for real polynomials*](https://arxiv.org/pdf/2207.08108v1), Math. Inequal. Appl. 26 (2023), 69–82; arXiv:2207.08108v1, §2, (6)–(12), pp. 5–7 (even degree), and (13)–(15), pp. 7–8 (odd degree), with the Rouché comparison there.
