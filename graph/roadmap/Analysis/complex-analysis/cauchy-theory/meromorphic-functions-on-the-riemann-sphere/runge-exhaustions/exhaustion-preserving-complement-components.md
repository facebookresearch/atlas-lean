# Compact exhaustion with every complementary component meeting the original complement

For every open $U\subseteq\mathbb C$ there are compact sets $K_n\subseteq U$ with $K_n\subseteq\operatorname{int}(K_{n+1})$, $\bigcup_nK_n=U$, and every compact subset of $U$ contained in some $K_n$. They can be chosen so that **every connected component** of $\widehat{\mathbb C}\setminus K_n$ meets $\widehat{\mathbb C}\setminus U$ for every $n$. Complements in this last condition are taken in the Riemann sphere, including infinity.

## Depends on

- [Subspace topology](../../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md): a component here is a maximal connected subset of the indicated complement, with its subspace topology on the sphere.
- [Chordal distance on the Riemann sphere](../../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md)
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): each compact is contained in the planar interior of the next.

## Proof depends on

- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md): for nonempty proper $U$, Lemma 6.1.7 starts with the closed pieces cut out inside $U$ by $|z|\le n$ and $d(z,\partial U)\ge1/n$; for $U=\mathbb C$ use closed discs.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md): the filled set is closed because the unfilled components of the open spherical complement are open; it is bounded because the exterior of a disc containing the original compact lies in the unfilled component of infinity.
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md): the increasing interiors of the original terms cover each compact subset in finitely many steps.
- [Distance and radius cutoffs give a compact exhaustion](distance-and-radius-cutoff-exhaustion.md)
- [Components of the spherical complement of a plane compact set are open](open-spherical-complement-components.md)
- [Filling complementary components inside an open set preserves compactness](compact-filling-inside-an-open-set.md)
- [Filling complementary components preserves interior nesting](filling-preserves-interior-nesting.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §9.2, Lemma 9.2.5, p. 213, refining §6.1, Lemma 6.1.7, p. 152. The interior formula and nesting for the initial distance-cutoff sets are posed in Exercise 6.1.8 (p. 152); the proof of Lemma 9.2.5 gives the filling step for the spherical complement (p. 213).
