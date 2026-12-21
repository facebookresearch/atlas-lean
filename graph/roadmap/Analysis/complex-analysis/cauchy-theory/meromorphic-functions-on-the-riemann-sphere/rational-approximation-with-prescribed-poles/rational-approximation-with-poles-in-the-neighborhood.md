# Rational approximation with poles in the given neighborhood

Let $f$ be holomorphic on an open set $U\subseteq\mathbb C$, and $K\subset U$ compact. Take a cycle $\Gamma$ in $U\setminus K$ homologous to zero in $U$ with winding number one on $K$. Here a cycle is a finite sum of closed piecewise $C^1$ paths, and homology to zero means its winding number vanishes outside $U$. For every $\varepsilon>0$ there is a rational $R$ with poles only on $\Gamma$ and with $|f(z)-R(z)|<\varepsilon$ on $K$. Thus its poles lie in the given neighborhood, off the compact set. A surrounding cycle with these properties exists for nonempty $K$.

## Depends on

- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability at every point of the open neighborhood.
- [Chordal distance on the Riemann sphere](../../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md): the spherical topology on $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$.
- [Rational Functions](../../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/holonomic-d-modules-and-regular-riemann-hilbert/regular-singular-connections/rational-functions.md)
- [Finite Local Ring](../../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/holonomic-d-modules-and-regular-riemann-hilbert/regular-singular-connections/finite-local-ring.md): a rational function has no pole at a finite point precisely when it is regular there.
- [Infinity Local Ring](../../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/holonomic-d-modules-and-regular-riemann-hilbert/regular-singular-connections/infinity-local-ring.md): regularity is also required at infinity if infinity is not an allowed pole.
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): uniform error on $K$ is measured by the supremum of the modulus of the difference.

## Proof depends on

- [Cauchy integral formula for a cycle](cauchy-integral-formula-for-a-cycle.md): for $z\in K$, $f(z)$ is the Cauchy integral over $\Gamma$, since $n(\Gamma;z)=1$.
- [Uniform pathwise Riemann-sum approximation](uniform-pathwise-riemann-sum-approximation.md): each path integral is uniformly approximated on $K$ by its Riemann sums, rational with poles on the path.
- [Nested admissible grids around a compact set and an inner region](../../admissible-grid/part-04/exists-nested-is-admissible-for.md): its inner reduced trace gives a surrounding cycle with index one on $K$ and zero outside $U$. This establishes existence of a suitable cycle, not the formula for an arbitrary prescribed cycle.

## Expansion

- Prove that if $f(z)=\frac1{2\pi i}\int_\Gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta$ for $z\in K$, and the Cauchy integral over each path of $\Gamma$ is approximated uniformly on $K$ by its Riemann sums, then for every $\varepsilon>0$ some rational function with poles only on $\Gamma$ is within $\varepsilon$ of $f$ on $K$ (Lebl, 2026, §9.2, proof of Lemma 9.2.1, pp. 209–210).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=209), version 1.10 (November 5, 2026), §9.2, Lemma 9.2.1, pp. 209–210, and §6.3.3, Lemma 6.3.7, pp. 160–163; §4.2, Theorem 4.2.2, p. 97.

## Related topics

- [Runge's theorem](../../../../approximation-theory/runge.md): no location is specified for poles outside the compact set in this form.
