# Reticulation bound for three caterpillar trees

This page bounds from above the reticulation number of three caterpillar trees on the same $n$ taxa, that is, the fewest reticulations a phylogenetic network needs to display all three.

**Setting.** A *phylogenetic network* on taxa $X$ ($|X| = n$) is a rooted acyclic directed graph whose leaves (in-degree $1$, out-degree $0$) are labelled bijectively by $X$, whose root has out-degree at least $2$, whose tree nodes have in-degree $1$ and out-degree $2$, and whose reticulations have in-degree at least $2$ and out-degree $1$. A network $N$ *displays* a rooted binary phylogenetic tree $T$ on $X$ if $T$ is obtained from $N$ by keeping one incoming arc at each reticulation, deleting unlabelled leaves recursively, and suppressing vertices of in-degree and out-degree one. For a set $\mathcal{T}$ of trees on $X$, the *reticulation number* $R(\mathcal{T})$ is the minimum, over networks displaying every tree of $\mathcal{T}$, of $\sum_v (\mathrm{indeg}(v) - 1)$ over the reticulations $v$. We write $R(T_1,T_2,T_3)$ for $R(\{T_1,T_2,T_3\})$. A *caterpillar* is a rooted binary phylogenetic tree in which every internal node has at least one leaf as its child.

**Proposition.** For rooted binary trees $T_1, T_2, T_3$ on the same $n$ taxa, if all three are caterpillars, $R(T_1,T_2,T_3) \le 2n - n^{1/3} - 2$.

## Expansion

Among three caterpillars, a Ramsey-type argument (via Erdős–Szekeres, where a tree is a permutation of the taxa and agreement subtrees correspond to monotone subsequences) guarantees a pair with a large common subtree. Merging that pair first saves the corresponding number of reticulations below the trivial $2(n-2)$, and the third tree is added with at most $n-2$ further reticulations.

## Sources

- Yufeng Wu and Louxin Zhang, "Bounding the number of reticulation events for displaying multiple trees in a phylogenetic network", Journal of Computer and System Sciences 152 (2025), 103657, <https://doi.org/10.1016/j.jcss.2025.103657>; numbering as in arXiv:2408.14202: Proposition 4.4.
