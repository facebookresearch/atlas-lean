# MST lower bound from nearest-neighbour weights

This page gives a lower bound on the weight of a minimum spanning tree of a weighted complete graph in which only some nodes may be leaves. The bound is used to skip candidate Steiner-point sets in an exact rectilinear Steiner tree search.

**Setting.** Let a weighted complete graph on nodes $1, \dots, n$ have weight $w_{vu}$ on the edge between nodes $v$ and $u$. Let $W(\mathrm{MST})$ be the total weight of a minimum spanning tree of this graph. For each node $v$, let $w_v = \min_{u \ne v} w_{vu}$, the weight of the lightest edge at $v$.

**Theorem.** Let a weighted complete graph on nodes $1, \dots, n$ be such that only nodes $1, \dots, r$ can have degree $1$ in a minimum spanning tree (Steiner nodes of degree $1$ never reduce the weight, so they are excluded). With $w_v = \min_{u \ne v} w_{vu}$, $W(\mathrm{MST}) \;\ge\; \sum_{v=1}^{n} w_v - \max_{1 \le v \le r} w_v$.

In the exact search, which enumerates candidate sets $T$ of Steiner points and computes a minimum spanning tree of the observed patterns together with $T$, a candidate subset $T$ whose bound already exceeds the best tree found so far can be skipped without computing its MST.

## Expansion

Every tree has at least two leaves, and all leaves are among nodes $1, \dots, r$, so the MST can be rooted at some eligible node $\rho$. Each non-root node $v$ is joined to its parent by an edge of weight $p_v \ge w_v$, so $W(\mathrm{MST}) = \sum_{v \ne \rho} p_v \ge \sum_v w_v - w_\rho \ge \sum_v w_v - \max_{v \le r} w_v$. Restricting the maximum to eligible nodes is what makes the bound tight enough to prune most subsets in practice.

## Sources

- S. A. Chowdhury, S. E. Shackney, K. Heselmeyer-Haddad, T. Ried, A. A. Schäffer, R. Schwartz, "Phylogenetic analysis of multiprobe fluorescence in situ hybridization data from tumor cell populations", Bioinformatics 29 (2013) i189–i198, Section 2.4, Theorem 3, Inequality (1), <https://doi.org/10.1093/bioinformatics/btt205> (PMC3694640).
