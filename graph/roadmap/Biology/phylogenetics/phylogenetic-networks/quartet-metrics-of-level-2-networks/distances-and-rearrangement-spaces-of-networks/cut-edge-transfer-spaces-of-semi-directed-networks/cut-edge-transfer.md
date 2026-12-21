# Cut edge transfer on rooted and semi-directed networks

Use a finite leaf set $X$ and identify networks up to isomorphism preserving the leaf labels and edge directions. In the rooted convention here, add a new root and an edge from it to the root of a [rooted binary phylogenetic network](../../../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md). The in- and out-degrees are $(0,1)$ at the new root, $(1,0)$ at leaves, $(1,2)$ at tree vertices and $(2,1)$ at reticulations. Parallel edges are allowed. The single edge from a root to a labelled leaf is also allowed.

A **semi-directed network** has a *rooted partner*: deleting the root of the partner, suppressing its child if it has degree two and forgetting directions except on edges entering reticulations gives the semi-directed network. Suppression joins the two remaining neighbours, retaining the direction into a reticulation; coincident neighbours give a loop. Subdivision is the inverse operation.

A rooted network is **level-1** if its underlying undirected cycles are vertex-disjoint and have length at least three. A semi-directed network is level-1 if it has a level-1 rooted partner. For **almost level-1** networks the cycles are still vertex-disjoint. In the rooted case at most one cycle may have length two. In the semi-directed case the short cycles allowed are at most two cycles of length two and no loop, or at most one loop and no cycle of length two.

A **cut edge transfer** (CET) moves a component attached by a cut edge, an edge whose deletion disconnects the underlying graph. Choose its ends $u,v$ with $u$ a tree vertex:

- In a rooted network the edge must run from $u$ to $v$.
- In a semi-directed network some rooted partner must have $u$ as a parent of $v$, or have both $u$ and $v$ as children of the root's child by cut edges.

Delete the edge and suppress $u$. Subdivide an edge in the component not containing $v$ by a new vertex $u'$. Join $u'$ to $v$ by an edge directed from $u'$ to $v$ in the rooted case and undirected in the semi-directed case.

## Depends on

- [Rooted Binary Network](../../../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md)

## Proof depends on

None.

## Sources

- Simone Linz and Kristina Wicke, "Exploring spaces of semi-directed level-1 networks", Journal of Mathematical Biology 87 (2023), 70, <https://doi.org/10.1007/s00285-023-02004-5>; numbering as in arXiv:2301.10818: Section 3 (Lemmas 3.1–3.2, CET definition), Section 4 (Lemmas 4.3–4.4, Theorem 4.5), Section 5.1 (Theorem 5.1, Lemma 5.2).
