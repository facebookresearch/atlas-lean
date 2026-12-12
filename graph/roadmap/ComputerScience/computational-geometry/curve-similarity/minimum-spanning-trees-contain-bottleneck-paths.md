# Minimum spanning trees contain bottleneck paths

Let $G$ be a finite simple graph with real edge weights $\omega$, not necessarily distinct and possibly negative. The *bottleneck* of a walk is the largest weight of an edge on it (and $-\infty$ for a walk with no edges), and a *bottleneck path* between vertices $s$ and $t$ is a path from $s$ to $t$ whose bottleneck is minimal. Let $T$ be a minimum spanning tree of $G$: a tree on the vertices of $G$ that uses only edges of $G$ and whose total weight is at most that of every spanning tree of $G$ (so $G$ is connected). Then for all vertices $s$ and $t$, the path from $s$ to $t$ in $T$ has bottleneck at most that of every walk from $s$ to $t$ in $G$; in particular it is a bottleneck path. Indeed, if its heaviest edge $e$ were heavier than the bottleneck of some walk from $s$ to $t$, that walk would have an edge $f$ joining the two components of $T - e$ with $\omega(f) < \omega(e)$, and $T - e + f$ would be a lighter spanning tree.

## Remarks

Computing a bottleneck path is stated on pages of its own.

- [Deterministic selection](bottleneck-path-linear.md) works on a graph given by a list of edges, with endpoints in range and linearly ordered keys. A monotone map sends the keys to the real weights, and each edge of the graph gets the least image of its listed occurrences. Breaking ties among the weights by edge index is one choice of keys. Each round finds the lower median key by linear-time selection. If $s$ and $t$ are joined by edges of key at most the median, it deletes the heavier edges and keeps only the component of $s$; otherwise it contracts the components of the lighter edges.
  - The search reports disconnection exactly when $t$ is unreachable from $s$. Otherwise it returns a simple path of minimal bottleneck, whose bottleneck equals that of the path between $s$ and $t$ in any minimum spanning tree.
  - It is charged at most $17n + 13808m + 1$ counted events for $n$ vertices and $m$ listed edges, so it runs in $O(n + m)$ time.
- [Kruskal's ranked forest followed by one traversal](ranked-kruskal-path.md) needs integer ranks of the edges that preserve strict comparisons of their weights. The graph need not be connected.
  - It returns no path exactly when $s$ and $t$ are disconnected. Otherwise it returns a simple path minimizing the largest weight among all walks between them.
  - [Its counted work](ranked-kruskal-path-work.md) is at most $m\lceil\log_2 m\rceil + n + 4m(\lfloor\log_2 n\rfloor + 2) + 6n + 2f + 2$ for $m$ edges and $f$ selected edges. When no ordered pair of endpoints repeats, it is at most $7n + 6m\lceil\log_2 n\rceil + 10m + 2$, that is, $O(m \log n)$.

## Related topics

- [Minimum spanning tree of a vertex list](../../approximation-algorithms/double-tree-approximation-for-metric-tsp/is-min-spanning.md)

## Sources

- S. Har-Peled, *Geometric Approximation Algorithms*, revised online chapter "Fréchet distance: How to walk your dog" (Chapter 33), <https://sarielhp.org/book/chapters/frechet.pdf>: Definition 33.1.4 (bottleneck edge and bottleneck path) and Claim 33.1.5 with its proof by exchanging edges outside the minimum spanning tree
