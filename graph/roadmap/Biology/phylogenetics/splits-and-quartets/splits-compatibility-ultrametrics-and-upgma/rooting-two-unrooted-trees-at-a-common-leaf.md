# Rooting two unrooted trees at a common leaf

Let $n\ge3$, and let $T$ be a finite tree whose leaves (the vertices of degree $1$) are labelled by the elements of $[n]$, each label carried by exactly one leaf, and whose other vertices all have degree at least $3$. Removing an edge $e$ leaves two components, and the split of $e$ is the pair of the sets of labels of their leaves. The split is nontrivial when neither endpoint of $e$ is a leaf.

Fix a label $a\in[n]$, let $p$ be the neighbor of the leaf labelled $a$, and let $T^a$ be the rooted tree on $[n]$ obtained by directing every edge of $T$ away from $p$. Then every internal vertex of $T^a$ has at least two children. Sending an internal vertex $v\ne p$ of $T^a$ to the edge joining $v$ to its parent is a bijection onto the edges of $T$ with nontrivial splits, and the side of that split not containing $a$ is the clade of $v$ in $T^a$.

Consequently, for two such trees $T,T'$ with the same labels, the number of nontrivial splits that belong to exactly one of $T$ and $T'$ equals $d_{\mathrm{RF}}(T^a,T'^a)$.

## Depends on

- [Tree (undirected simple graph)](../../../../GraphTheory/paths-cycles-connectivity/trees/tree.md)
- [Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance](rooted-trees-on-labelled-leaves-and-their-clades.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds and links the pages that a proof of the lemma needs. The read source states the reduction to rooted trees and the correspondence between splits and clades without proof (pp. 1392–1393 and 1396) and credits the reduction to W. H. E. Day's 1985 paper, which was not read here.

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, [A linear time solution to the labeled Robinson–Foulds distance problem](https://doi.org/10.1093/sysbio/syac028), Syst. Biol. 71 (2022), 1391–1403, Notation and Concepts and The Robinson–Foulds distance (RF), pp. 1392–1393, for the bipartitions of the internal edges and the distance between unrooted trees, and for the reduction to rooted trees with an arbitrarily chosen leaf as root, credited to Day (1985); Algorithm, p. 1396, for the correspondence between the bipartitions of the branches of an unrooted tree and the clades of its rooted counterpart. Directing the edges away from the neighbor of the leaf, rather than from the leaf, keeps two children at every internal vertex.

## Related topics

- [Clusters seen from a leaf are edge sides](cluster-eq-edge-side.md) — unrooted binary trees
- [Robinson–Foulds distance](rf-dist.md) — unrooted binary trees, with clusters seen from a leaf
