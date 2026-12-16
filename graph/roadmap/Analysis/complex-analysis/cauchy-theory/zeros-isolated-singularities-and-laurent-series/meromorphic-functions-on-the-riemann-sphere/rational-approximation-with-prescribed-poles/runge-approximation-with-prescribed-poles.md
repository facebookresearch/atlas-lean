# Runge’s theorem with prescribed pole locations

Let $f:U\to\mathbb C$ be holomorphic on an open set $U\subseteq\mathbb C$, and $K\subset U$ compact. Let $S\subseteq\widehat{\mathbb C}\setminus K$ meet every component of the complement of $K$ in the sphere. For every $\varepsilon>0$ there is a rational $R$ whose poles on the sphere all belong to $S$ and such that $|f(z)-R(z)|<\varepsilon$ for all $z\in K$. The poles need not exhaust $S$.

## Depends on

- [Compact subset](../../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Chordal distance on the Riemann sphere](../../../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md): the spherical topology on $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$.
- [Connected space](../../../../../../Topology/general-topology/connectedness/connected-space.md): a component is a maximal connected subset.
- [Subspace topology](../../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the complement has the subspace topology of the sphere.
- [Topological space](../../../../../../Topology/topological-spaces/topological-space.md)
- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability at every point of the open neighborhood.
- [Uniform rational approximation with prescribed pole locations](uniform-approximation-with-prescribed-poles.md)

## Proof depends on

- [Rational approximation with poles in the given neighborhood](rational-approximation-with-poles-in-the-neighborhood.md): choose a surrounding cycle, then approximate by its Cauchy Riemann sum, a finite sum of simple kernels.
- [Relocating the pole of a Cauchy kernel](relocating-the-pole-of-a-cauchy-kernel.md): for each kernel pick a permitted pole in the same complementary component. Approximate the kernels separately to sufficiently small errors and sum with their coefficients.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=212), version 1.10 (November 5, 2026), §9.2, Theorem 9.2.3 and its proof, p. 212.

## Related topics

- [Runge's theorem](../../../../../approximation-theory/runge.md): no location is specified for poles outside the compact set in this form.
