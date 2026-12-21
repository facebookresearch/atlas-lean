# Tree profiles: a single consensus of two trees

For a profile of two unrooted binary
phylogenetic trees on the taxa `X`, seen from a reference taxon `a`, with $n_1$ and $n_2$ internal
splits of which they share $k$, the generalized score of the partition into one class is $4k$, that
of the partition into singletons is $n_1 + n_2$, and the single class scores higher exactly when
$4k > n_1 + n_2$. For $n \ge 3$ taxa both trees have $n - 3$ internal splits, so the single class
scores higher exactly when they share more than half of them, that is when $2k > n - 3$.

Source's version: Proposition 1 there takes two trees with any numbers $n_1$ and $n_2$ of internal
edges, not necessarily resolved, where here both trees are binary. Its proof writes
$W^1 = 2 \times k$ and concludes $k > (n_1 + n_2)/2$; $W^1 = 4k$ and the criterion
$4k > n_1 + n_2$ are derived here from its Definition 1.

## Sources

- A. Guénoche, "Multiple consensus trees: a method to separate divergent genes", BMC Bioinformatics 14 (2013), 46, Proposition 1.
