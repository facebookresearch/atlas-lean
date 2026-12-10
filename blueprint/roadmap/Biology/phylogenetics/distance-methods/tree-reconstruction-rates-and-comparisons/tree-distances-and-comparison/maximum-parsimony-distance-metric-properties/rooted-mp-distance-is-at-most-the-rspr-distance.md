# Rooted MP distance is at most the rSPR distance

This page compares the maximum parsimony distance of two rooted binary phylogenetic trees with the same distance on their unrooted versions, and with the unrooted and rooted subtree prune and regraft (SPR) distances.

Let $T_1, T_2$ be rooted binary phylogenetic trees on a taxon set $X$ with $|X| = n$: the root has degree 2 and every other vertex has degree 1 (a leaf) or 3. A character is a map $f : X \to \{1,\dots,r\}$ and $l_f(T)$ its parsimony score on $T$ (the minimum number of edges whose endpoints receive different states, over extensions of $f$ to all vertices). An extension of $f$ is a map from all vertices of $T$ to the states that agrees with $f$ on the leaves. The **maximum parsimony distance** is

$$
d_{MP}(T_1,T_2) = \max_f\,\big|l_f(T_1) - l_f(T_2)\big|,
$$

the maximum over all characters on $X$ with any number of states. The unrooted version $\tilde T_i$ of $T_i$ is the unrooted binary tree obtained by suppressing the root, that is, by deleting the root vertex of degree 2 and joining its two neighbours by a new edge. An SPR move cuts an edge of a tree, which prunes a subtree, and regrafts that subtree by the cut edge to a new vertex that subdivides an edge of the rest of the tree. Vertices of degree 2 are then suppressed. For unrooted trees, $d_{SPR}$ is the minimum number of SPR moves that change one tree into the other. $d_{rSPR}(T_1,T_2)$ is the rooted SPR distance, the minimum number of SPR moves on rooted trees (as defined by Linz and Semple) that change $T_1$ into $T_2$.

**Theorem.** For rooted binary trees with unrooted versions $\tilde T_i$, $d_{MP}(T_1,T_2) = d_{MP}(\tilde T_1,\tilde T_2) \le d_{SPR}(\tilde T_1,\tilde T_2) \le d_{rSPR}(T_1,T_2)$.

## Sources

- Mareike Fischer, Steven Kelk, "On the Maximum Parsimony distance between phylogenetic trees", arXiv (2014); Annals of Combinatorics (2016). Theorem 3.11. <https://doi.org/10.48550/arXiv.1402.1553>. Published version: Annals of Combinatorics 20(1) (2016), 87–113, <https://doi.org/10.1007/s00026-015-0298-1>; the locator refers to the arXiv version.
