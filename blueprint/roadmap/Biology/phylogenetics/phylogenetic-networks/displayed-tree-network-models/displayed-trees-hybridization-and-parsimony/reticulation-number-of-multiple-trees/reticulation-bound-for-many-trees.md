# Reticulation bound for many trees

This page bounds from above the reticulation number of a set of $m$ rooted binary phylogenetic trees on the same $n$ taxa, that is, the fewest reticulations a network needs to display them all, and compares it with the trivial bound $(m-1)(n-2)$.

**Setting.** A *phylogenetic network* on taxa $X$ ($|X| = n$) is a rooted acyclic directed graph whose leaves (in-degree $1$, out-degree $0$) are labelled bijectively by $X$, whose root has out-degree at least $2$, whose tree nodes have in-degree $1$ and out-degree $2$, and whose reticulations have in-degree at least $2$ and out-degree $1$. A network $N$ *displays* a rooted binary phylogenetic tree $T$ on $X$ if $T$ is obtained from $N$ by keeping one incoming arc at each reticulation, deleting unlabelled leaves recursively, and suppressing vertices of in-degree and out-degree one. For a set $\mathcal{T}$ of trees on $X$, the *reticulation number* $R(\mathcal{T})$ is the minimum, over networks displaying every tree of $\mathcal{T}$, of $\sum_v (\mathrm{indeg}(v) - 1)$ over the reticulations $v$.

**Theorem.** For a set $\mathcal{T}$ of $m$ rooted binary trees on the same $n$ taxa,
$$R(\mathcal{T}) \le (m-1)(n-2) - \begin{cases} \Theta(m\sqrt m), & m \le n(n-1) + \tfrac16,\\ \Theta(n^3), & \text{otherwise.} \end{cases}$$

## Expansion

The constructions are tree-child networks built from lineage taxon strings: for each taxon a common supersequence of the strings it has in the different trees yields a network whose reticulation number is the total excess length, and many trees force many shared subsequences, which is where the $m\sqrt m$ and $n^3$ savings come from.

## Sources

- Yufeng Wu and Louxin Zhang, "Bounding the number of reticulation events for displaying multiple trees in a phylogenetic network", Journal of Computer and System Sciences 152 (2025), 103657, <https://doi.org/10.1016/j.jcss.2025.103657>; numbering as in arXiv:2408.14202: Theorem 5.1.
