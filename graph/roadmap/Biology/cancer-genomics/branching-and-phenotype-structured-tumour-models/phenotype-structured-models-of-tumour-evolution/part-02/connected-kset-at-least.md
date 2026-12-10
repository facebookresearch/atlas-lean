# Connected gene sets of size $k$ scoring at least $B$

For an interaction graph $I$ on
genes $G$, a binary mutation matrix $M$, censoring indicators $c$, a size $k$ and a threshold
$B$, some set $S \subseteq G$ of $k$ genes whose induced subgraph $I[S]$ is connected has score
$w(S) \ge B$. Connectedness is Mathlib's `SimpleGraph.Connected`, which requires a nonempty
vertex set: the empty set is not connected, so for $k = 0$ this never holds. This is the
threshold version of the max connected $k$-set log-rank problem.

## Sources

- Altieri, Hansen and Vandin, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, the max connected $k$-set log-rank problem.
