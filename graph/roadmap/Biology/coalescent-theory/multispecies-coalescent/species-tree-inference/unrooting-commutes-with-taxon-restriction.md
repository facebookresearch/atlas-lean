# Unrooting a gene tree commutes with taxon restriction

**Lemma.** Let $G$ be a rooted binary gene tree with leaves labeled by a taxon set $X$, and let $S$ be a nonempty subset of $X$. Write $G(S)$ for the rooted restriction: take the smallest subtree spanning the leaves in $S$, root it at their most recent common ancestor, and suppress the nonroot vertices of degree two. Write $U(H)$ for the unrooted topology of a rooted tree $H$, obtained by forgetting its root and suppressing that vertex if it has degree two. The restriction $U(G)(S)$ uses the smallest subtree of $U(G)$ spanning $S$ and suppresses all vertices of degree two. Then, as leaf-labeled unrooted topologies,

$$
U(G(S)) = U(G)(S).
$$

**Proof by splits.** This is a deduction for each individual tree, separate from the distributional marginalization in Allman, Degnan and Rhodes, Section 4.3, Lemma 5. An edge with one side $A$ gives the unordered pair $A\cap S$ and $S\setminus(A\cap S)$ on restriction. Discard the split if either side is empty: exactly the other edges lie on paths between retained leaves. Suppressing a degree-two vertex merely identifies two edges with the same restricted split. Forgetting the root exchanges the roles of the two sides when needed and changes no unordered split. Both procedures therefore retain exactly the same distinct splits. Equivalently, both suppress the degree-two vertices of the same spanning subtree, including its root if necessary. For a singleton both return the single leaf.

## Depends on

- [Gene Tree](../gene-tree.md)
- [Restrict Clusters](../restrict-clusters.md)
- [Unrooted Topology](../unrooted-topology.md)

## Sources

- E. S. Allman, J. H. Degnan and J. A. Rhodes, Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent, J. Math. Biol. 62 (2011; online 2010), 833–862, Section 4.3, Lemma 5 and the preceding paragraph (marginalization over the unrooted restriction $T(S)$ and its rooted analogue). <https://doi.org/10.1007/s00285-010-0355-7>
