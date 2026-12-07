# No fixed state count suffices for MP distance

This page concerns the number of states that a character needs in order to give the largest difference of parsimony scores between two binary phylogenetic trees. It asks whether characters with a fixed number $r$ of states are always enough to compute the maximum parsimony distance.

Let $T_1, T_2$ be phylogenetic trees on a taxon set $X$ with $|X| = n$. An unrooted tree is binary if each of its vertices has degree 1 (a leaf) or 3. A rooted tree is binary if its root has degree 2 and each other vertex has degree 1 or 3. A character is a map $f : X \to \{1,\dots,r\}$ and $l_f(T)$ its parsimony score on $T$ (the minimum number of edges whose endpoints receive different states, over extensions of $f$ to all vertices). An extension of $f$ is a map from all vertices of $T$ to the states that agrees with $f$ on the leaves. A character that uses exactly $r$ states is an $r$-state character. The **maximum parsimony distance** is

$$
d_{MP}(T_1,T_2) = \max_f\,\big|l_f(T_1) - l_f(T_2)\big|,
$$

the maximum over all characters on $X$ with any number of states. A character $g$ does strictly worse than a character $f$ on $T_1, T_2$ if $|l_g(T_1) - l_g(T_2)| < |l_f(T_1) - l_f(T_2)|$.

**Theorem.** The number of states cannot be fixed in advance: for every $r > 1$ there are binary trees on $(r+1)^2$ taxa for which every $r$-state character does strictly worse than some $(r+1)$-state character.

## Sources

- Mareike Fischer, Steven Kelk, "On the Maximum Parsimony distance between phylogenetic trees", arXiv (2014); Annals of Combinatorics (2016). Theorem 3.16. <https://doi.org/10.48550/arXiv.1402.1553>. Published version: Annals of Combinatorics 20(1) (2016), 87–113, <https://doi.org/10.1007/s00026-015-0298-1>; the locator refers to the arXiv version.
