# A node's tentative distance is its distance when Dijkstra's algorithm scans it

Let $G = (V, E)$, $c$ and $s$ be as on [Dijkstra's algorithm for nonnegative edge costs](dijkstra-s-algorithm.md), with $c(e) \ge 0$ for every edge $e$. In every run of Dijkstra's algorithm, when a node $v$ is scanned, its tentative distance is $d[v] = \mu(s, v)$.

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)
- [Dijkstra's algorithm for nonnegative edge costs](dijkstra-s-algorithm.md)

## Proof depends on

- [Shortest paths exist when edge costs are nonnegative](shortest-paths-exist-for-nonnegative-costs.md)
- [Subpaths of shortest paths are shortest paths](subpaths-of-shortest-paths.md)
- [Shortest-path distances do not decrease along a shortest path](distances-do-not-decrease-along-shortest-paths.md)
- [Finite tentative distances are path costs](tentative-distances-are-path-costs.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.3, proof of Theorem 10.5, second step, pp. 197–198, and the comment at deleteMin in Fig. 10.6, p. 198.
- E. Demaine, J. Ku and J. Solomon, *Lecture 13: Dijkstra's Algorithm*, lecture notes, 6.006 Introduction to Algorithms, Massachusetts Institute of Technology, Spring 2020, p. 3, for the version that starts with every vertex in the queue (p. 2): the proof of the correctness claim shows, by induction on the order of removal from $Q$, that each vertex $v$ satisfies $d(s, v) = \delta(s, v)$ as soon as it is removed.
