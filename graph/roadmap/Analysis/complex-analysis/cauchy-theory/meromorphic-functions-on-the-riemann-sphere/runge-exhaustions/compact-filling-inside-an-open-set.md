# Filling complementary components inside an open set preserves compactness

**Lemma (Lebl, proof of Lemma 9.2.5).** Let $U\subseteq\mathbb C$ be open and let $A\subseteq U$ be compact. Form $A^U$ by adjoining to $A$ every connected component of $\widehat{\mathbb C}\setminus A$ that is contained entirely in $U$. Then $A^U$ is a compact subset of $U$. The components of $\widehat{\mathbb C}\setminus A^U$ are exactly the components that were not adjoined; each meets $\widehat{\mathbb C}\setminus U$.

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Chordal distance on the Riemann sphere](../../../../../Dynamics/complex-dynamics/fatou-components-of-rational-maps/chordal-dist.md)

## Proof depends on

- [Components of the spherical complement of a plane compact set are open](open-spherical-complement-components.md): the union of the retained components is open. The component containing infinity is retained.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §9.2, proof of Lemma 9.2.5, p. 213, the construction of the filled compact and identification of its remaining complementary components.
