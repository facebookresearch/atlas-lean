# A single sequence of rational functions with prescribed poles approximates on every compact subset

Let $U\subseteq\mathbb C$ be open. Choose $S\subseteq\widehat{\mathbb C}\setminus U$ meeting each connected component of $\widehat{\mathbb C}\setminus U$. For every holomorphic $f:U\to\mathbb C$ there is a sequence of rational functions $R_n$, each having all its poles on the sphere in $S$, such that $R_n\to f$ uniformly on every compact subset of $U$. The same sequence works for all those subsets. A pole at infinity is permitted only when $\infty\in S$.

## Depends on

- [Subspace topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Rational Functions](../../../../../AlgebraicGeometry/constructible-sheaves-and-d-modules/holonomic-d-modules-and-regular-riemann-hilbert/regular-singular-connections/rational-functions.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md): a component here is a maximal connected subset of the indicated complement, with its subspace topology on the sphere.
- [Chordal distance on the Riemann sphere](../../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md)

## Proof depends on

- [Runge’s theorem with prescribed pole locations](../rational-approximation-with-prescribed-poles/runge-approximation-with-prescribed-poles.md)
- [Compact exhaustion with every complementary component meeting the original complement](exhaustion-preserving-complement-components.md): each component of the complement of $K_n$ contains a point of the original complement and hence the entire connected component of that point in the original complement. It therefore meets $S$. Approximate with error $1/n$ on $K_n$; any fixed compact of $U$ lies in every sufficiently late $K_n$.

## Related topics

- [Uniform rational approximation with prescribed pole locations](../rational-approximation-with-prescribed-poles/uniform-approximation-with-prescribed-poles.md): the fixed-compact approximation problem.
- [Runge's theorem](../../../../approximation-theory/runge.md): its rational approximants on a single compact set have no prescribed pole set.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §9.2, Corollary 9.2.6 with proof, p. 213; the fixed-compact input is Theorem 9.2.3, p. 212.
