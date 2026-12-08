# Caterpillars maximize the TBR neighbourhood size

This page asks which unrooted binary trees with a given number of leaves have the most neighbours under one tree bisection and reconnection (TBR) operation, and how many neighbours those trees have.

Let $\mathcal T$ be an unrooted binary phylogenetic tree with leaf set of size $n\ge4$. In such a tree every vertex has degree 1 or 3, and the leaves carry distinct labels. A **tree bisection and reconnection (TBR)** operation deletes an edge, splitting $\mathcal T$ into two subtrees, and reconnects them by a new edge joining a point of an edge (or the vertex) of one subtree to a point of an edge of the other, suppressing degree-2 vertices. The TBR neighbourhood $N_{\mathrm{TBR}}(\mathcal T)$ is the set of trees, other than $\mathcal T$, obtainable by one TBR operation. A **caterpillar** is a tree in which every non-leaf vertex is adjacent to a leaf.

Deleting an edge of $\mathcal T$ splits its leaf set into two parts $A|B$, which is a **split** of $\mathcal T$. The split is non-trivial when both parts have at least two leaves. Let $\Gamma(\mathcal T)=\sum_{A|B}|A|\,|B|$, the sum over all non-trivial splits $A|B$ of $\mathcal T$.

**Theorem.** Among all unrooted binary trees $\mathcal T$ on a leaf set of size $n\ge4$, $|N_{\mathrm{TBR}}(\mathcal T)|$ is maximized exactly by the caterpillars, for which $|N_{\mathrm{TBR}}(\mathcal T)|=\tfrac23n^3-4n^2+\tfrac{16}3n+2$.

## Expansion

All shape dependence of $|N_{\mathrm{TBR}}(\mathcal T)|$ lives in $\Gamma(\mathcal T)$. This quantity is largest for caterpillars, which have splits of every size $2,\dots,n-2$.

## Sources

- Peter J. Humphries, Taoyang Wu, "On the neighbourhoods of trees", arXiv (2012). Corollary 4.2. <https://doi.org/10.48550/arXiv.1202.2203>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3) (2013), 721–728, <https://doi.org/10.1109/tcbb.2013.66>; the locator above refers to the arXiv version.
