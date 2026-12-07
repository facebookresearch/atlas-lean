# Number of SPR operations on a binary tree

This page counts the subtree prune and regraft (SPR) operations that can be applied to an unrooted binary tree. It counts operations, not the distinct trees that they produce.

Let $\mathcal T$ be an unrooted binary phylogenetic tree with leaf set of size $n\ge4$. In such a tree every vertex has degree 1 or 3, and the leaves carry distinct labels. A **tree bisection and reconnection (TBR)** operation deletes an edge, splitting $\mathcal T$ into two subtrees, and reconnects them by a new edge joining a point of an edge (or the vertex) of one subtree to a point of an edge of the other, suppressing degree-2 vertices. The resulting tree must differ from $\mathcal T$. **SPR** is the special case in which the reconnection point of one subtree is its old attachment point. An operation is specified by the deleted edge and the reconnection, not only by the tree it produces. The number of SPR operations is the number of distinct SPR operations on $\mathcal T$, counted in this sense.

**Theorem.** Let $\mathcal T$ be an unrooted binary tree on $n\ge4$ leaves. The number of SPR operations is $4(n-2)(n-3)$.

## Sources

- Peter J. Humphries, Taoyang Wu, "On the neighbourhoods of trees", arXiv (2012). Theorem 3.3. <https://doi.org/10.48550/arXiv.1202.2203>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3) (2013), 721–728, <https://doi.org/10.1109/tcbb.2013.66>; the locator above refers to the arXiv version.
