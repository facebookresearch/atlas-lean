# Demetrescu–Italiano fully dynamic all-pairs shortest paths

Demetrescu and Italiano maintain all-pairs shortest-path distances in a directed graph with nonnegative real weights under updates that change all edges at one vertex, in $O(n^2 \log^3 n)$ amortized time per update with constant-time distance queries, by tracking locally shortest paths.

**Theorem (Demetrescu and Italiano, 2004).** Fix a vertex set $V$ with $n = |V| \ge 2$ and consider directed graphs on $V$ with edge weights in $\mathbb{R}_{\ge 0} \cup \{+\infty\}$ (weight $+\infty$ meaning that the edge is absent). A *vertex update* picks a vertex $v$ and changes the weights of an arbitrary set of edges incident to $v$ (this includes inserting and deleting such edges); a *distance query* asks for the shortest-path distance $d(x, y)$ from $x$ to $y$, which is $+\infty$ when $y$ is unreachable from $x$. There is a deterministic data structure, using additions and comparisons of weights, that answers every distance query in $O(1)$ worst-case time, reports a shortest $x$–$y$ path in time proportional to its number of edges, and supports any sequence of vertex updates in

$$
O(n^2 \log^3 n)
$$

amortized time per update: starting from the graph with no edges, any sequence of $k \ge 1$ vertex updates takes $O(k\, n^2 \log^3 n)$ total time.

## Expansion

A path is *locally shortest* if every proper subpath is a shortest path; every shortest path is locally shortest, and under unique shortest paths there are at most $mn$ locally shortest paths in total, where $m$ is the number of finite-weight edges. The data structure stores, for every pair, all locally shortest paths implicitly (each as an extension of two shorter ones) in priority queues keyed by weight, and an update recomputes the affected paths with a Dijkstra-like procedure on locally shortest paths. To handle fully dynamic sequences the authors introduce *historical* and *locally historical* paths, which keep paths that were shortest at some time since their last update, and a smoothing strategy that bounds the number of such paths created per update, giving the amortized $O(n^2\log^3 n)$ bound. Ties are broken consistently so that the uniqueness assumption holds.

A formalization needs the subpath-optimality characterization, the counting lemmas for locally shortest and historical paths, and the amortized analysis of the smoothing strategy.

Key unstated prerequisites needed before this node is ready for formalization:

- Optimal substructure: every subpath of a shortest path is a shortest path, with nonnegative weights.
- Counting lemma: with unique shortest paths, a locally shortest path is determined by its first edge and its last vertex, so there are at most $mn$ of them.
- Consistent tie-breaking that makes shortest paths unique while preserving distances.
- Amortized bound on the number of locally historical paths created by a sequence of vertex updates under smoothing.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Demetrescu and G. F. Italiano, "A new approach to dynamic all pairs shortest paths", Journal of the ACM 51(6) (2004), 968–992, [https://doi.org/10.1145/1039488.1039492](https://doi.org/10.1145/1039488.1039492) (main result as stated in the abstract: deterministic, $O(n^2\log^3 n)$ amortized time per update, unit worst-case time per distance query, optimal worst-case path reporting, for directed graphs with non-negative real-valued edge weights).
