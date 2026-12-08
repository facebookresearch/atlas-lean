# Size of the SPR neighbourhood of a binary tree

This page asks how many distinct trees can be reached from an unrooted binary tree by one subtree prune and regraft (SPR) operation, and whether that number depends on the shape of the tree.

Let $\mathcal T$ be an unrooted binary phylogenetic tree with leaf set of size $n\ge4$. In such a tree every vertex has degree 1 or 3, and the leaves carry distinct labels. A **tree bisection and reconnection (TBR)** operation deletes an edge, splitting $\mathcal T$ into two subtrees, and reconnects them by a new edge joining a point of an edge (or the vertex) of one subtree to a point of an edge of the other, suppressing degree-2 vertices. **SPR** is the special case in which the reconnection point of one subtree is its old attachment point. The SPR neighbourhood $N_{\mathrm{SPR}}(\mathcal T)$ is the set of trees, other than $\mathcal T$, obtainable by one SPR operation.

**Theorem.** For every unrooted binary tree $\mathcal T$ on $n\ge4$ leaves, $|N_{\mathrm{SPR}}(\mathcal T)|=2(n-3)(2n-7)$, independent of the shape of $\mathcal T$.

## Sources

- Peter J. Humphries, Taoyang Wu, "On the neighbourhoods of trees", arXiv (2012). Corollary 3.4 (after Allen and Steel). <https://doi.org/10.48550/arXiv.1202.2203>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3) (2013), 721–728, <https://doi.org/10.1109/tcbb.2013.66>; the locator above refers to the arXiv version.
