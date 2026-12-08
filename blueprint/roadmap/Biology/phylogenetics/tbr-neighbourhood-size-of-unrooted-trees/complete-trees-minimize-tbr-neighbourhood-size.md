# Complete trees minimize TBR neighbourhood size

This page asks which unrooted binary trees with a given number of leaves have the fewest neighbours under one tree bisection and reconnection (TBR) operation.

Let $\mathcal T$ be an unrooted binary phylogenetic tree with leaf set of size $n\ge4$. In such a tree every vertex has degree 1 or 3, and the leaves carry distinct labels. A **tree bisection and reconnection (TBR)** operation deletes an edge, splitting $\mathcal T$ into two subtrees, and reconnects them by a new edge joining a point of an edge (or the vertex) of one subtree to a point of an edge of the other, suppressing degree-2 vertices. The TBR neighbourhood $N_{\mathrm{TBR}}(\mathcal T)$ is the set of trees, other than $\mathcal T$, obtainable by one TBR operation.

Deleting an edge of $\mathcal T$ splits its leaf set into two parts $A|B$, which is a **split** of $\mathcal T$. The split is non-trivial when both parts have at least two leaves. A **cluster** of $\mathcal T$ is a set of leaves that is one part of a split. Let $k\ge0$ be such that $3\cdot2^k\le n<3\cdot2^{k+1}$. The tree $\mathcal T$ is **complete** if (i) it has a cluster of size $2^{k+1}$, and (ii) every cluster $Y$ with $2\le|Y|\le2^{k+1}$ is the union of two disjoint clusters $Y_1,Y_2$ with $|Y_1|=2^j$ and $2^{j-1}\le|Y_2|<2^{j+1}$ for some $j$. Let $\Gamma(\mathcal T)=\sum_{A|B}|A|\,|B|$, the sum over all non-trivial splits $A|B$ of $\mathcal T$.

**Theorem.** Among all unrooted binary trees $\mathcal T$ on a leaf set of size $n\ge4$, $|N_{\mathrm{TBR}}(\mathcal T)|$ is minimized exactly by the complete (maximally balanced) trees.

## Expansion

All shape dependence of $|N_{\mathrm{TBR}}(\mathcal T)|$ lives in $\Gamma(\mathcal T)$. This quantity is smallest for complete trees, in which most splits cut off clusters of size a power of $2$.

## Sources

- Peter J. Humphries, Taoyang Wu, "On the neighbourhoods of trees", arXiv (2012). Theorem 4.5. <https://doi.org/10.48550/arXiv.1202.2203>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3) (2013), 721–728, <https://doi.org/10.1109/tcbb.2013.66>; the locator above refers to the arXiv version.
