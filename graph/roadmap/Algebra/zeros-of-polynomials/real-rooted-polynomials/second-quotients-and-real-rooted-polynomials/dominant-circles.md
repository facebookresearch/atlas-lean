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

- [Normalizing the first two coefficients](normalize.md)
- [Finite thresholds for the second quotients](thresholds.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Proof depends on

- [Normalizing the first two coefficients](normalize.md)
- [Finite thresholds for the second quotients](thresholds.md)
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche-closed-ball.md)

## Expansion

The two tail estimates have lengths $k$ and $m-k$. In even degree the bound at the central split can be an equality, so the coefficient hypothesis is strict. In odd degree the finite-sum comparison (15) itself is strict. Apply Rouché to the central monomial on each boundary.

## Related results

- [The strict coefficient test on a disk](https://github.com/facebookresearch/atlas-lean/blob/1bf6ca6411a927c0658ea026c8f98b8d620b24b5/graph/roadmap/Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/pellet-tests-and-graeffe-root-squaring/coefficient-test.md)
- [A successful Pellet test counts roots with multiplicity](https://github.com/facebookresearch/atlas-lean/blob/1bf6ca6411a927c0658ea026c8f98b8d620b24b5/graph/roadmap/Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/pellet-tests-and-graeffe-root-squaring/pellet-count.md)

## Sources

- K. Bielenova, H. Nazarenko and A. Vishnyakova, [*A sufficient condition for a complex polynomial to have only simple zeros and an analog of Hutchinson’s theorem for real polynomials*](https://arxiv.org/pdf/2207.08108v1), Math. Inequal. Appl. 26 (2023), 69–82; arXiv:2207.08108v1, §2, (6)–(12), pp. 5–7 (even degree), and (13)–(15), pp. 7–8 (odd degree), with the Rouché comparison there.
