# NP-hardness of the state-bounded MP distance

This page asks how hard it is to compute the maximum parsimony distance between two phylogenetic trees when only characters with at most a fixed number of states are allowed, for example only two-state characters.

Let $T_1, T_2$ be phylogenetic trees (rooted or unrooted, not necessarily binary) on a taxon set $X$. A character is a map $f : X \to C$ to a finite set $C$ of states, and its number of states is the size of its image $f(X)$. An extension of $f$ to a tree $T$ assigns a state to every vertex of $T$ and agrees with $f$ on the leaves. The parsimony score $l_f(T)$ is the least number of edges of $T$ whose two endpoints get different states, over all extensions of $f$ to $T$. Let $d_{MP}(T_1,T_2) = \max_f |l_f(T_1) - l_f(T_2)|$ be their [maximum parsimony distance](maximum-parsimony-distance-is-a-metric-bounded-by-spr.md), the maximum being taken over all characters on $X$. For an integer $i$, let $d^i_{MP}$ be the same maximum restricted to characters with at most $i$ states. A character is optimal when it attains the maximum.

**Theorem.** For every fixed $i \ge 2$, computing $d^i_{MP}(T_1,T_2)$ is NP-hard.

Two facts used throughout: changing the state of one taxon changes a parsimony score by at most one; and from any optimal character with $l_f(T_1) < l_f(T_2)$ one can build, in polynomial time, an optimal character that is constant on every set of sibling leaves (children of a vertex all of whose children are leaves) of $T_1$.

## Expansion

Hardness for two-state characters is shown by a reduction from Cubic Max Cut: the trees are built from the graph so that the parsimony difference of a binary character measures the number of edges cut by the corresponding vertex bipartition, and the monochromatic-sibling lemma lets one restrict to characters that respect the gadgets. Hardness for unrestricted characters is shown separately, and neither hardness result implies the other.

## Sources

- Mareike Fischer, Steven Kelk, "On the Maximum Parsimony distance between phylogenetic trees", arXiv (2014); Annals of Combinatorics (2016). Section 4, Corollary 4.7, with the lemma for $i = 2$ in Section 4 and the lemma for $i = 3$ in the Appendix. <https://doi.org/10.48550/arXiv.1402.1553>. Published version: Annals of Combinatorics 20(1) (2016), 87–113, <https://doi.org/10.1007/s00026-015-0298-1>; locators above refer to the arXiv version.
