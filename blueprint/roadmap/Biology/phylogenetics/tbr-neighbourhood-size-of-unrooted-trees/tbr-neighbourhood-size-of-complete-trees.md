# TBR neighbourhood size of complete trees

This page asks how fast the number of neighbours of a complete (maximally balanced) unrooted binary tree under one tree bisection and reconnection (TBR) operation grows with the number of leaves.

Let $\mathcal T$ be an unrooted binary phylogenetic tree with leaf set of size $n\ge4$. In such a tree every vertex has degree 1 or 3, and the leaves carry distinct labels. A **tree bisection and reconnection (TBR)** operation deletes an edge, splitting $\mathcal T$ into two subtrees, and reconnects them by a new edge joining a point of an edge (or the vertex) of one subtree to a point of an edge of the other, suppressing degree-2 vertices. The TBR neighbourhood $N_{\mathrm{TBR}}(\mathcal T)$ is the set of trees, other than $\mathcal T$, obtainable by one TBR operation.

Deleting an edge of $\mathcal T$ splits its leaf set into two parts, which is a **split** of $\mathcal T$. A **cluster** of $\mathcal T$ is a set of leaves that is one part of a split. Let $k\ge0$ be such that $3\cdot2^k\le n<3\cdot2^{k+1}$. The tree $\mathcal T$ is **complete** if (i) it has a cluster of size $2^{k+1}$, and (ii) every cluster $Y$ with $2\le|Y|\le2^{k+1}$ is the union of two disjoint clusters $Y_1,Y_2$ with $|Y_1|=2^j$ and $2^{j-1}\le|Y_2|<2^{j+1}$ for some $j$. Here $\lfloor\log_2n\rfloor$ is the largest integer $m$ with $2^m\le n$, and $O(n^2)$ is a quantity whose absolute value is at most a constant times $n^2$.

**Proposition.** Every complete tree $\mathcal T$ on $n\ge4$ leaves is a tree for which $|N_{\mathrm{TBR}}(\mathcal T)|=4n^2\lfloor\log_2n\rfloor+O(n^2)$.

## Expansion

All shape dependence of $|N_{\mathrm{TBR}}(\mathcal T)|$ lives in the sum of $|A|\,|B|$ over the non-trivial splits $A|B$ of $\mathcal T$. In a complete tree, most splits cut off clusters of size a power of $2$.

## Sources

- Peter J. Humphries, Taoyang Wu, "On the neighbourhoods of trees", arXiv (2012). Corollary 4.8. <https://doi.org/10.48550/arXiv.1202.2203>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3) (2013), 721–728, <https://doi.org/10.1109/tcbb.2013.66>; the locator above refers to the arXiv version.
