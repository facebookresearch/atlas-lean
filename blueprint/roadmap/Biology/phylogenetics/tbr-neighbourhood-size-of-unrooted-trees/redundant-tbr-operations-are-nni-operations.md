# Redundant TBR operations are NNI operations

This page asks when two different tree bisection and reconnection (TBR) operations on the same unrooted binary tree can produce the same tree. The answer matters when one counts the neighbours of a tree by counting the operations on it.

Let $\mathcal T$ be an unrooted binary phylogenetic tree with leaf set of size $n\ge4$. In such a tree every vertex has degree 1 or 3, and the leaves carry distinct labels. A **tree bisection and reconnection (TBR)** operation deletes an edge, splitting $\mathcal T$ into two subtrees, and reconnects them by a new edge joining a point of an edge (or the vertex) of one subtree to a point of an edge of the other, suppressing degree-2 vertices. The resulting tree must differ from $\mathcal T$. An operation is specified by the deleted edge and the reconnection, not only by the tree it produces, so distinct operations may produce the same tree. **SPR** is the special case in which the reconnection point of one subtree is its old attachment point. **NNI** is the further special case of moves across a single internal edge, in which two subtrees hanging from opposite ends of one internal edge are swapped.

**Lemma.** Let $\mathcal T$ be an unrooted binary tree on $n\ge4$ leaves. Two distinct TBR operations producing the same tree must both be NNI operations.

## Expansion

Distinct operations can produce the same tree only when both are NNIs. So when one counts the trees reachable by one operation, the only overcount to correct comes from NNI operations.

## Sources

- Peter J. Humphries, Taoyang Wu, "On the neighbourhoods of trees", arXiv (2012). Lemma 3.1. <https://doi.org/10.48550/arXiv.1202.2203>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3) (2013), 721–728, <https://doi.org/10.1109/tcbb.2013.66>; the locator above refers to the arXiv version.
