# Convex characters suffice for the MP distance

This page concerns which characters must be searched to compute the maximum parsimony distance between two phylogenetic trees. It asks whether the search can be restricted to characters that are convex on one of the two trees, and on which of the two trees.

Let $T_1, T_2$ be phylogenetic trees (rooted or unrooted) on a taxon set $X$ with $|X| = n$. A character is a map $f : X \to \{1,\dots,r\}$ and $l_f(T)$ its parsimony score on $T$ (the minimum number of edges whose endpoints receive different states, over extensions of $f$ to all vertices). An extension of $f$ is a map from all vertices of $T$ to the states that agrees with $f$ on the leaves. The **maximum parsimony distance** is

$$
d_{MP}(T_1,T_2) = \max_f\,\big|l_f(T_1) - l_f(T_2)\big|,
$$

the maximum over all characters on $X$ with any number of states. A character with $r$ states is **convex** on $T$ if $l_f(T) = r - 1$.

**Theorem.** (Convex characters suffice.) For any character $f$ that is convex on neither tree and satisfies $l_f(T_1) \ge l_f(T_2)$ there is a character $\hat f$, with at least as many states, that is convex on $T_2$ and has $|l_{\hat f}(T_1) - l_{\hat f}(T_2)| \ge |l_f(T_1) - l_f(T_2)|$; symmetrically, if $l_f(T_1) \le l_f(T_2)$, such an $\hat f$ exists that is convex on $T_1$. Hence $d_{MP}$ is attained by a character convex on one of the two trees.

**Remark.** Convexity on the tree with the smaller score is essential. Let $T_1 = ((1,2),3,4,(5,6))$ be the caterpillar written in Newick format (nested parentheses group taxa), let $T_2$ be the star on $6$ leaves (one internal vertex joined to every leaf), and let $f = AABBAB$, which means $f(1)=A$, $f(2)=A$, $f(3)=B$, $f(4)=B$, $f(5)=A$, $f(6)=B$. Then $l_f(T_1) = 2 < 3 = l_f(T_2)$, while every character convex on the star has difference $0$. This corrects the first sentence of Theorem 3.6 of arXiv:1402.1553, which says that $\hat f$ can always be taken convex on $T_2$; its proof assumes $l_f(T_1) \ge l_f(T_2)$, and the example shows that the unconditional statement fails.

## Expansion

States are split along the edges of $T_2$ until the character becomes convex there, and each split increases the score on $T_1$ at least as much as on $T_2$.

## Sources

- Mareike Fischer, Steven Kelk, "On the Maximum Parsimony distance between phylogenetic trees", arXiv (2014); Annals of Combinatorics (2016). Theorem 3.6. <https://doi.org/10.48550/arXiv.1402.1553>. Published version: Annals of Combinatorics 20(1) (2016), 87–113, <https://doi.org/10.1007/s00026-015-0298-1>; the locator refers to the arXiv version.
