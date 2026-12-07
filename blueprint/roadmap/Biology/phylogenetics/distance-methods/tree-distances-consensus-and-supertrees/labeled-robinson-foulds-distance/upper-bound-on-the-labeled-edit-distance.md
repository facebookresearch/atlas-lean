# Upper bound on the labeled edit distance

This page is about the edit distance between two unrooted trees with two node labels. It asks how large that distance can be, given the number of internal nodes and the number of internal bad edges. A bad edge is an edge whose bipartition the other tree does not have.

Let $\mathcal{L}$ be a leaf set and $\Lambda$ a label set with two labels ($|\Lambda| = 2$). In an unrooted tree on $\mathcal{L}$, the leaves (nodes of degree one) are in one-to-one correspondence with $\mathcal{L}$, and the other nodes are internal and have degree at least 3. Such a tree is **labeled** if each internal node $x$ carries $\lambda(x) \in \Lambda$. An edge that joins two internal nodes is internal. An internal node is binary if its degree is 3, and a tree is binary if all its internal nodes are binary. For an internal node $x$, $\mathrm{Ch}(x)$ is the set of nodes adjacent to $x$. The edit operations are:

- **contraction** of an internal edge $\{x,y\}$ with $\lambda(x) = \lambda(y)$, identifying $x$ and $y$;
- **extension** of a non-binary node $x$ along a proper subset $X \subsetneq \mathrm{Ch}(x)$ of its children with $|X| \ge 2$, creating a new child $y$ of $x$ adopting $X$, with $\lambda(y) = \lambda(x)$;
- **flip** of a node $x$ to a label $\lambda' \in \Lambda$ with $\lambda' \ne \lambda(x)$.

For unrooted labeled trees $T, T'$ on $\mathcal{L}$, $\delta(T, T')$ is the minimum length of a sequence of edit operations that transforms $T$ into $T'$. When an edge is removed, two subtrees remain, and the bipartition of the edge is the unordered pair of their leaf sets. An edge is **bad** if its bipartition is not shared by the other tree. Here $n$ is the number of internal nodes of each tree. $e$ is the number of internal bad edges of $T$, and $e'$ is the number of internal bad edges of $T'$. A bound is tight if some pair of trees attains it.

**Lemma.** For unrooted labeled trees $T, T'$ with two labels ($|\Lambda| = 2$): if $T, T'$ have $n$ internal nodes each and $e, e'$ internal bad edges, then $\delta(T,T') \le e + e' + n$; for binary trees $e = e'$ and the bound $2e + n$ is tight.

## Depends on

- [Robinson–Foulds distance](../../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/rf-dist.md)
- [Edit distance on node-labeled trees is a metric](edit-distance-on-node-labeled-trees-is-a-metric.md)

## Proof depends on

None.

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk, M. Lafond and G. Lobinska, "A generalized Robinson–Foulds distance for labeled trees", BMC Genomics 21 (Suppl 10) (2020), Lemma 5 and the remark after it (Fig. 4), <https://doi.org/10.1186/s12864-020-07011-0>, PMCID: PMC7677779.
