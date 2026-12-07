# Maximum parsimony distance is NP-hard to compute

This page asks how hard it is to compute the maximum parsimony distance between two phylogenetic trees on the same taxa, when the characters over which the maximum is taken may use any number of states.

Let $T_1, T_2$ be phylogenetic trees (rooted or unrooted, not necessarily binary) on a taxon set $X$. A character is a map $f : X \to C$ to a finite set $C$ of states. An extension of $f$ to a tree $T$ assigns a state to every vertex of $T$ and agrees with $f$ on the leaves. The parsimony score $l_f(T)$ is the least number of edges of $T$ whose two endpoints get different states, over all extensions of $f$ to $T$. Let $d_{MP}(T_1,T_2) = \max_f |l_f(T_1) - l_f(T_2)|$ be their [maximum parsimony distance](maximum-parsimony-distance-is-a-metric-bounded-by-spr.md), where the maximum is taken over all characters $f$ on $X$. A character is optimal when it attains this maximum.

**Theorem.** Computing $d_{MP}(T_1,T_2)$ is NP-hard.

Two facts used throughout: changing the state of one taxon changes a parsimony score by at most one; and from any optimal character with $l_f(T_1) < l_f(T_2)$ one can build, in polynomial time, an optimal character that is constant on every set of sibling leaves (children of a vertex all of whose children are leaves) of $T_1$.

So although $d_{MP}$ is a natural lower bound for the SPR distance, which is itself NP-hard, computing the lower bound is not easier in the worst case.

## Expansion

Hardness for unrestricted characters is shown separately from hardness for two-state characters, by a reduction from Cubic Maximum Independent Set, in which an optimal character colours the vertices of a maximum independent set with the root state; neither hardness result implies the other.

## Sources

- Mareike Fischer, Steven Kelk, "On the Maximum Parsimony distance between phylogenetic trees", arXiv (2014); Annals of Combinatorics (2016). Section 4, Theorem 4.6. <https://doi.org/10.48550/arXiv.1402.1553>. Published version: Annals of Combinatorics 20(1) (2016), 87–113, <https://doi.org/10.1007/s00026-015-0298-1>; locators above refer to the arXiv version.
