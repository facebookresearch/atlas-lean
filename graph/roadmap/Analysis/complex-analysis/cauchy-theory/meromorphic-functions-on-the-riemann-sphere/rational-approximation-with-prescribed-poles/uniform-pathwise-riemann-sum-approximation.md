# Uniform pathwise Riemann-sum approximation

Let $f$ be [holomorphic](../../cauchy-riemann-equations/holomorphic-function.md) on an open set $U\subseteq\mathbb C$, let $K\subset U$ be [compact](../../../../../Topology/compactness/compact-subsets/compact-subset.md), and let $\gamma:[0,1]\to U$ be a piecewise-$C^1$ path that never meets $K$. Given $\varepsilon>0$, some partition $0=t_0<t_1<\cdots<t_k=1$ makes the Riemann sum

$$S(z)=\sum_{j=1}^k\frac{f(\gamma(t_j))}{\gamma(t_j)-z}\bigl(\gamma(t_j)-\gamma(t_{j-1})\bigr)$$

approximate the Cauchy integral uniformly on $K$:

$$\left|\int_\gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta-S(z)\right|\le\varepsilon\quad\text{for every }z\in K.$$

Here $\gamma$ is piecewise $C^1$ if it is continuous and some partition $0=s_0<s_1<\cdots<s_m=1$ makes it $C^1$ on each $[s_{i-1},s_i]$, with one-sided derivatives at the ends. The path need not be closed, and $\gamma'$ may vanish. The Cauchy integral is

$$\int_\gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta=\sum_{i=1}^m\int_{s_{i-1}}^{s_i}\frac{f(\gamma(t))}{\gamma(t)-z}\,\gamma'(t)\,dt.$$

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)
- [Partition of an interval](../../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the path on each closed piece.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Heine–Borel theorem](../../../../../Topology/metric-spaces/heine-borel.md): the unit interval is compact.
- [Tychonoff's theorem](../../../../../Topology/compactness/tychonoff-theorem.md): for the product of $K$ and the unit interval.
- [Continuity on a compact uniform space implies uniform continuity](../../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the speed is bounded on each piece.
- [Norm of an integral under a constant bound](../../../../harmonic-analysis/real-variable-methods/fractional-maximal-averages-of-sobolev-gradients/integral-norm-under-a-constant-bound.md)

## Related topics

- [Right-endpoint chord sums for a Cauchy integral](../../the-general-cauchy-theorem-and-integral-formula/right-endpoint-chord-sums-for-a-cauchy-integral.md): the same sums for a closed path that is regular on its pieces, in the limit as the mesh tends to zero.
- [Complex integral along a piecewise smooth path](../../contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md): the integral for paths whose derivative does not vanish inside the pieces.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=209), version 1.10 (November 5, 2026), §9.2, proof of Lemma 9.2.1, pp. 209–210.
- Version read: J. Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (November 5, 2026), PDF SHA-256 e36ed0826abe88402553dcd96230899a6b6477988e29754878d10efbe818a1b1.
