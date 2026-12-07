# Pairing of maximal bad subtrees in labeled trees

This page compares two unrooted labeled trees on the same leaf set through their bad edges, which are edges whose bipartition the other tree does not have. It asks how a maximal region of bad edges in one tree corresponds to a region of the other tree.

Let $\mathcal{L}$ be a leaf set and $\Lambda$ a finite label set. In an unrooted tree on $\mathcal{L}$, the leaves (nodes of degree one) are in one-to-one correspondence with $\mathcal{L}$, and the other nodes are internal and have degree at least 3. Such a tree is **labeled** if each internal node $x$ carries $\lambda(x) \in \Lambda$. An edge is terminal if it touches a leaf, and internal otherwise. When an edge is removed, two subtrees remain. The bipartition of the edge is the unordered pair of their leaf sets. $\mathcal{B}(T)$ is the set of nontrivial bipartitions of $T$, which are the bipartitions of its internal edges.

Let $T, T'$ be unrooted labeled trees on $\mathcal{L}$. An edge is **bad** if its bipartition is not shared by the other tree, and **good** otherwise. Terminal edges are always good. In a subtree $S$ of $T$, an edge of $S$ is terminal in $S$ if one of its ends has degree one in $S$, and internal in $S$ otherwise. The terminal bipartitions of $S$ are the bipartitions, in $T$, of its terminal edges. A maximal subtree whose internal edges are bad and whose terminal edges are good is a **maximal bad subtree**. The terminal edges of such a subtree are good, so $T'$ has edges with the same bipartitions.

**Lemma.** Let $T, T'$ be unrooted labeled trees on $\mathcal{L}$. For each maximal subtree $S$ of $T$ whose internal edges are bad and whose terminal edges are good, the edges of $T'$ with the same terminal bipartitions span a unique subtree $S'$, which is a maximal bad subtree of $T'$.

## Depends on

- [Robinson–Foulds distance](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)

## Proof depends on

None.

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk, M. Lafond and G. Lobinska, "A generalized Robinson–Foulds distance for labeled trees", BMC Genomics 21 (Suppl 10) (2020), Lemma 3, <https://doi.org/10.1186/s12864-020-07011-0>, PMCID: PMC7677779.
