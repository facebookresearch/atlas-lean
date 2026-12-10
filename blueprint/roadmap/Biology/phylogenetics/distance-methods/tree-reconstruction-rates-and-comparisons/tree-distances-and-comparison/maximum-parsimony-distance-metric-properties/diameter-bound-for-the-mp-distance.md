# Diameter bound for the MP distance

This page concerns the largest value that the maximum parsimony distance can take between two phylogenetic trees on $n$ taxa. It answers the question with an upper bound that depends on $n$ only.

Let $T_1, T_2$ be phylogenetic trees (rooted or unrooted) on a taxon set $X$ with $|X| = n$. A character is a map $f : X \to \{1,\dots,r\}$ and $l_f(T)$ its parsimony score on $T$ (the minimum number of edges whose endpoints receive different states, over extensions of $f$ to all vertices). An extension of $f$ is a map from all vertices of $T$ to the states that agrees with $f$ on the leaves. The **maximum parsimony distance** is

$$
d_{MP}(T_1,T_2) = \max_f\,\big|l_f(T_1) - l_f(T_2)\big|,
$$

the maximum over all characters on $X$ with any number of states.

**Theorem.** (Diameter bound.) $d_{MP}(T_1,T_2) \le n - 2\sqrt n + 1$.

## Expansion

The diameter bound is tight: there are pairs of trees on $9$ taxa attaining $n - 2\sqrt n + 1 = 4$.

## Sources

- Mareike Fischer, Steven Kelk, "On the Maximum Parsimony distance between phylogenetic trees", arXiv (2014); Annals of Combinatorics (2016). Theorem 3.15. <https://doi.org/10.48550/arXiv.1402.1553>. Published version: Annals of Combinatorics 20(1) (2016), 87–113, <https://doi.org/10.1007/s00026-015-0298-1>; the locator refers to the arXiv version.
