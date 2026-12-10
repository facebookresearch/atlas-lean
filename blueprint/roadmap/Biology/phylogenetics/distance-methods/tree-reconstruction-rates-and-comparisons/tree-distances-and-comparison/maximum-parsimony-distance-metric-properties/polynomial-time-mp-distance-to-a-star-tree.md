# Polynomial-time MP distance to a star tree

This page asks whether the maximum parsimony distance between two phylogenetic trees becomes easier to compute in a special case, namely when one of the two trees is a star tree.

Let $T_1, T_2$ be phylogenetic trees (rooted or unrooted, not necessarily binary) on a taxon set $X$ with $n = |X|$ taxa. The star tree on $X$ has one internal vertex, and every leaf is joined to that vertex by one edge. A character is a map $f : X \to C$ to a finite set $C$ of states, and its state classes are the sets of taxa that $f$ gives the same state. An extension of $f$ to a tree $T$ assigns a state to every vertex of $T$ and agrees with $f$ on the leaves. The parsimony score $l_f(T)$ is the least number of edges of $T$ whose two endpoints get different states, over all extensions of $f$ to $T$. Let $d_{MP}(T_1,T_2) = \max_f |l_f(T_1) - l_f(T_2)|$ be their [maximum parsimony distance](maximum-parsimony-distance-is-a-metric-bounded-by-spr.md), the maximum being taken over all characters $f$ on $X$.

**Lemma.** If one of the two trees is a star tree, $d_{MP}(T_1,T_2)$ can be computed in polynomial time.

## Expansion

When one tree is a star, its parsimony score is $n$ minus the size of the largest state class, which makes the maximization tractable.

## Sources

- Mareike Fischer, Steven Kelk, "On the Maximum Parsimony distance between phylogenetic trees", arXiv (2014); Annals of Combinatorics (2016). Section 4, the unnumbered star-tree lemma at the start of the section. <https://doi.org/10.48550/arXiv.1402.1553>. Published version: Annals of Combinatorics 20(1) (2016), 87–113, <https://doi.org/10.1007/s00026-015-0298-1>; locators above refer to the arXiv version.
