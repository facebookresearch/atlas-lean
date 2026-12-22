# Right-endpoint chord sums for a Cauchy integral

Let $U\subseteq\mathbb C$ be open, $f:U\to\mathbb C$ holomorphic, and $\gamma:[0,1]\to U$ a closed piecewise $C^1$ path, regular on its smooth pieces, including at their one-sided endpoints. Let $K\subset U$ be compact and disjoint from the trace of $\gamma$. For a partition $P$ given by $0=t_0<t_1<\cdots<t_m=1$, form the rational function

$$R_P(z)=\sum_{j=1}^{m}\frac{f(\gamma(t_j))}{\gamma(t_j)-z}\bigl(\gamma(t_j)-\gamma(t_{j-1})\bigr).$$

As the mesh $\max_j(t_j-t_{j-1})$ tends to zero, these sums converge uniformly for $z\in K$ to the unnormalized Cauchy integral

$$\int_\gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta.$$

The possible poles of $R_P$ are sampled points on the trace. Each numerator uses the actual chord increment, not the derivative of the path at a partition point.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): the original function is holomorphic on the given open set.
- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): restrict the density to the trace of the oriented path.
- [Partition of an interval](../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md): the sampling parameter is the right endpoint of each subinterval.
- [Rational Functions](../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/holonomic-d-modules-and-regular-riemann-hilbert/regular-singular-connections/rational-functions.md): each summand is a scalar multiple of the reciprocal of a linear polynomial in the evaluation variable.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): the same subdivision must work for all evaluation points in the compact set.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): uniform convergence concerns the supremum of the approximation error over the evaluation set.

## Proof depends on

- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../../Topology/topological-spaces/compact-iff-sequentially-compact.md): $F(z,t)=f(\gamma(t))/(\gamma(t)-z)$ is continuous on the compact product $K\times[0,1]$. Its variation when only $t$ changes by less than the mesh tends to zero uniformly in $z$: otherwise a convergent subsequence would contradict continuity.
- [Fundamental theorem of contour integration](../contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): apply the endpoint formula to the identity primitive along the subarc, splitting at smooth-piece endpoints as needed. Integrating the frozen value $F(z,t_j)$ against $d\zeta$ gives exactly the $j$-th chord term.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): the finitely many smooth pieces have a common finite speed bound $B$. If the variation of $F$ on one partition interval is at most $\delta$, the error there is at most $\delta B(t_j-t_{j-1})$, by adding the estimates on its smooth subpieces. Summing the interval lengths gives one, leaving a bound uniform in $z$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=210), v1.10 (November 5, 2026), §9.2, proof of Lemma 9.2.1, printed p. 210. The estimate is for one path; the lemma on [p. 209](https://www.jirka.org/ca/ca.pdf#page=209) sums the paths of a cycle and divides by $2\pi i$ to approximate the holomorphic function. For the path convention see Definition 3.1.1, p. 52.
