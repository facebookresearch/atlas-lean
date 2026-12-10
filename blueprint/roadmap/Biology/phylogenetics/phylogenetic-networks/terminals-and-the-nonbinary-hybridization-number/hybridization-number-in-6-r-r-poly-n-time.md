# Hybridization number in 6^r r! poly(n) time

This page concerns the running time of a bounded-search algorithm. The algorithm computes the hybridization number of two rooted, not necessarily binary phylogenetic trees, together with a network that attains it.

Let $T_1, T_2$ be rooted phylogenetic trees on taxon set $\mathcal X$, $|\mathcal X| = n$, not necessarily binary. A network displays a tree if the tree can be obtained from the network by deleting nodes and edges and then suppressing nodes with indegree and outdegree both equal to 1. A binary refinement of a tree $T$ is a binary tree whose clusters include all clusters of $T$. The reticulation number of a network is the sum, over its nodes of positive indegree, of the indegree minus one. The hybridization number $r$ of $T_1, T_2$ is the minimum reticulation number of a rooted phylogenetic network displaying binary refinements of both trees. An optimal network is a network that displays binary refinements of both trees and has reticulation number $r$. Here $r!$ is the factorial of $r$, and $\mathrm{poly}(n)$ is a polynomial in $n$.

**Theorem.** The hybridization number $r$ of two rooted, not necessarily binary trees can be computed, with an optimal network, in time $6^r\, r! \cdot \mathrm{poly}(n)$.

## Expansion

Deleting a single taxon lowers $r$ by at most one. An optimal network yields an ordering of taxa (an ST-set tree sequence) whose successive removal lowers $r$ by one each time. The algorithm branches on at most $6r$ candidate taxa, collapses common pendant subtrees after each deletion, and recurses with parameter $r-1$. It then reinserts the deleted taxa to rebuild the network, and this gives the $6^r r!$ search tree.

## Sources

- Teresa Piovesan, Steven Kelk, "A simple fixed parameter tractable algorithm for computing the hybridization number of two (not necessarily binary) trees", arXiv (2012); IEEE/ACM Transactions on Computational Biology and Bioinformatics (2013). Section 6. <https://doi.org/10.48550/arXiv.1207.6090>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(1) (2013), 18–25, <https://doi.org/10.1109/tcbb.2012.134>; the locator above refers to the arXiv version.
