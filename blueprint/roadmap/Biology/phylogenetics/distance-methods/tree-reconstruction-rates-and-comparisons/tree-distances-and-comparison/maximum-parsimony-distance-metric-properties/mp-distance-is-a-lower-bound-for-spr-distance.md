# MP distance is a lower bound for SPR distance

This page compares the maximum parsimony distance with the subtree prune and regraft (SPR) distance between two unrooted binary phylogenetic trees. It asks how the difference of the parsimony scores of a character on the two trees relates to the number of SPR moves between them.

Let $T_1, T_2$ be unrooted binary phylogenetic trees on a taxon set $X$ with $|X| = n$, so every vertex has degree 1 (a leaf) or 3. A character is a map $f : X \to \{1,\dots,r\}$ and $l_f(T)$ its parsimony score on $T$ (the minimum number of edges whose endpoints receive different states, over extensions of $f$ to all vertices). An extension of $f$ is a map from all vertices of $T$ to the states that agrees with $f$ on the leaves. The **maximum parsimony distance** is

$$
d_{MP}(T_1,T_2) = \max_f\,\big|l_f(T_1) - l_f(T_2)\big|,
$$

the maximum over all characters on $X$ with any number of states. A character with $r$ states is **convex** on $T$ if $l_f(T) = r - 1$. An SPR move cuts an edge of a tree, which prunes a subtree, and regrafts that subtree by the cut edge to a new vertex that subdivides an edge of the rest of the tree. Vertices of degree 2 are then suppressed. $d_{SPR}(T_1,T_2)$ is the minimum number of SPR moves that change $T_1$ into $T_2$.

**Theorem.** (SPR lower bound.) For binary trees, $|l_f(T_1) - l_f(T_2)| \le d_{SPR}(T_1,T_2)$ for every character $f$, so $d_{MP}(T_1,T_2) \le d_{SPR}(T_1,T_2)$.

## Expansion

The SPR bound uses the theorem of Bruen and Bryant that exactly $l_f(T) - (r-1)$ SPR moves are needed to make an $r$-state character $f$ convex: one SPR move changes any parsimony score by at most one.

## Sources

- Mareike Fischer, Steven Kelk, "On the Maximum Parsimony distance between phylogenetic trees", arXiv (2014); Annals of Combinatorics (2016). Theorem 3.8. <https://doi.org/10.48550/arXiv.1402.1553>. Published version: Annals of Combinatorics 20(1) (2016), 87–113, <https://doi.org/10.1007/s00026-015-0298-1>; the locator refers to the arXiv version.
