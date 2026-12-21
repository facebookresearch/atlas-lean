# The priority-queue version of Dijkstra's algorithm makes a run of Dijkstra's algorithm

Let $G = (V, E)$, $c$ and $s$ be as on [Dijkstra's algorithm with an addressable priority queue](dijkstra-with-a-node-priority-queue.md), with $c(e) \ge 0$ for every edge $e$. In every run of that algorithm, just before each call of $\mathrm{deleteMin}$, the queue $Q$ consists of the nodes $v$ with $d[v] < +\infty$ that $\mathrm{deleteMin}$ has not yet returned, and the key of each of them is $d[v]$. Hence, counting the nodes that $\mathrm{deleteMin}$ has returned as scanned, each call of $\mathrm{deleteMin}$ followed by the treatment of the edges out of the node $u$ that it returns is a scan of $u$ as on [Dijkstra's algorithm for nonnegative edge costs](dijkstra-s-algorithm.md), and the run, read this way, is a run of Dijkstra's algorithm.

## Depends on

- [Dijkstra's algorithm for nonnegative edge costs](dijkstra-s-algorithm.md)
- [Dijkstra's algorithm with an addressable priority queue](dijkstra-with-a-node-priority-queue.md)

## Proof depends on

- [Finite tentative distances are path costs](tentative-distances-are-path-costs.md)
- [A node's tentative distance is its distance when Dijkstra's algorithm scans it](scanned-node-has-its-distance.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.3, the caption of Fig. 10.5, p. 197 (the queue holds the pairs $(v, d[v])$ of the reached unscanned nodes, a node being reached when its tentative distance is finite), and p. 198 (the unscanned reached nodes are kept in an addressable priority queue keyed by their tentative distances, so that deleteMin extracts the next node to be scanned; Fig. 10.6).
- J. Erickson, *Algorithms*, 1st ed., 2019, Sect. 8.6, for the same algorithm (Fig. 8.11, p. 285): Lemmas 8.3 and 8.4 with their proofs and the paragraph after them, pp. 286–287 (each vertex is extracted at most once; it is inserted the first time its distance becomes finite, each later change of its distance is followed by a decrease of its key, and its distance does not change after it is extracted).
