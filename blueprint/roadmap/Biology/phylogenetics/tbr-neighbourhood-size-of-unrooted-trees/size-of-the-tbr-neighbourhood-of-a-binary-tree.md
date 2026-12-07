# Size of the TBR neighbourhood of a binary tree

This page asks how many distinct trees can be reached from an unrooted binary tree by one tree bisection and reconnection (TBR) operation. It expresses that number through the splits of the tree.

Let $\mathcal T$ be an unrooted binary phylogenetic tree with leaf set of size $n\ge4$. In such a tree every vertex has degree 1 or 3, and the leaves carry distinct labels. A **tree bisection and reconnection (TBR)** operation deletes an edge, splitting $\mathcal T$ into two subtrees, and reconnects them by a new edge joining a point of an edge (or the vertex) of one subtree to a point of an edge of the other, suppressing degree-2 vertices. The TBR neighbourhood $N_{\mathrm{TBR}}(\mathcal T)$ is the set of trees, other than $\mathcal T$, obtainable by one TBR operation.

Deleting an edge of $\mathcal T$ splits its leaf set into two parts $A|B$, which is a **split** of $\mathcal T$. The split is non-trivial when both parts have at least two leaves. Define

$$\Gamma(\mathcal T)=\sum_{A|B}|A|\,|B|,$$

the sum over all non-trivial splits $A|B$ of $\mathcal T$ (a quantity closely related to the Wiener index).

**Theorem.** For every unrooted binary tree $\mathcal T$ on $n\ge4$ leaves, $|N_{\mathrm{TBR}}(\mathcal T)|=4\,\Gamma(\mathcal T)-(4n-2)(n-3)$.

For $n=4$, $\Gamma=4$ and the formula gives the two alternative quartet topologies.

## Expansion

Distinct operations can produce the same tree only when both are NNIs, and each NNI neighbour is produced by a fixed number of operations. So subtracting the overcount from the number of TBR operations gives the neighbourhood size. All shape dependence therefore lives in $\Gamma(\mathcal T)$.

## Sources

- Peter J. Humphries, Taoyang Wu, "On the neighbourhoods of trees", arXiv (2012). Theorem 3.6. <https://doi.org/10.48550/arXiv.1202.2203>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3) (2013), 721–728, <https://doi.org/10.1109/tcbb.2013.66>; the locator above refers to the arXiv version.
