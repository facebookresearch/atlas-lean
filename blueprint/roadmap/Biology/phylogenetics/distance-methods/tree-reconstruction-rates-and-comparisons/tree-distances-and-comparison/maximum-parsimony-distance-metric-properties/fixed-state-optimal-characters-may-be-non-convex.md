# Fixed-state optimal characters may be non-convex

This page concerns the maximum parsimony distance when only characters with a fixed number of states are allowed. It asks whether a character that gives the largest score difference among such characters can still be chosen convex on one of the two trees.

Let $T_1, T_2$ be phylogenetic trees (rooted or unrooted) on a taxon set $X$ with $|X| = n$. A character is a map $f : X \to \{1,\dots,r\}$ and $l_f(T)$ its parsimony score on $T$ (the minimum number of edges whose endpoints receive different states, over extensions of $f$ to all vertices). An extension of $f$ is a map from all vertices of $T$ to the states that agrees with $f$ on the leaves. A character that uses exactly $r$ states is an $r$-state character. The **maximum parsimony distance** is

$$
d_{MP}(T_1,T_2) = \max_f\,\big|l_f(T_1) - l_f(T_2)\big|,
$$

the maximum over all characters on $X$ with any number of states. A character with $r$ states is **convex** on $T$ if $l_f(T) = r - 1$.

**Lemma.** If the number of states is fixed, this can fail. That is, the maximum of $|l_f(T_1) - l_f(T_2)|$ over the $r$-state characters $f$ for a fixed $r$ need not be attained by a character convex on one of the two trees: there are trees $T_1, T_2$ and a number $r$ of states such that every $r$-state character attaining this maximum is convex on neither $T_1$ nor $T_2$.

## Sources

- Mareike Fischer, Steven Kelk, "On the Maximum Parsimony distance between phylogenetic trees", arXiv (2014); Annals of Combinatorics (2016). Lemma 3.7. <https://doi.org/10.48550/arXiv.1402.1553>. Published version: Annals of Combinatorics 20(1) (2016), 87–113, <https://doi.org/10.1007/s00026-015-0298-1>; the locator refers to the arXiv version.
