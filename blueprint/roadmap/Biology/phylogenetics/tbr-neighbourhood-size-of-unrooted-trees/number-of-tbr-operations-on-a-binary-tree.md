# Number of TBR operations on a binary tree

This page counts the tree bisection and reconnection (TBR) operations that can be applied to an unrooted binary tree. It counts operations, not the distinct trees that they produce, and it expresses the count through the splits of the tree.

Let $\mathcal T$ be an unrooted binary phylogenetic tree with leaf set of size $n\ge4$. In such a tree every vertex has degree 1 or 3, and the leaves carry distinct labels. A **tree bisection and reconnection (TBR)** operation deletes an edge, splitting $\mathcal T$ into two subtrees, and reconnects them by a new edge joining a point of an edge (or the vertex) of one subtree to a point of an edge of the other, suppressing degree-2 vertices. The resulting tree must differ from $\mathcal T$. An operation is specified by the deleted edge and the reconnection, not only by the tree it produces. The number of TBR operations is the number of distinct TBR operations on $\mathcal T$, counted in this sense.

Deleting an edge of $\mathcal T$ splits its leaf set into two parts $A|B$, which is a **split** of $\mathcal T$. The split is non-trivial when both parts have at least two leaves. Define

$$\Gamma(\mathcal T)=\sum_{A|B}|A|\,|B|,$$

the sum over all non-trivial splits $A|B$ of $\mathcal T$ (a quantity closely related to the Wiener index).

**Theorem.** Let $\mathcal T$ be an unrooted binary tree on $n\ge4$ leaves. The number of TBR operations is $4\Gamma(\mathcal T)-4(n-2)(n-3)$.

## Expansion

Count TBR operations edge by edge. Removing an edge inducing the split $A|B$ leaves two subtrees whose numbers of possible attachment points grow linearly in $|A|$ and $|B|$. So the number of reconnections is a product whose sum over all edges is an affine expression in $\Gamma(\mathcal T)$ with coefficients depending only on $n$. Reconnections that restore $\mathcal T$ are discarded.

## Sources

- Peter J. Humphries, Taoyang Wu, "On the neighbourhoods of trees", arXiv (2012). Theorem 3.5. <https://doi.org/10.48550/arXiv.1202.2203>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3) (2013), 721–728, <https://doi.org/10.1109/tcbb.2013.66>; the locator above refers to the arXiv version.
