# Correctness of Dijkstra's algorithm

Let $G = (V, E)$, $c$ and $s$ be as on [Dijkstra's algorithm for nonnegative edge costs](dijkstra-s-algorithm.md), with $c(e) \ge 0$ for every edge $e$. At the end of every run of Dijkstra's algorithm, $d[v] = \mu(s, v)$ for every node $v \in V$.

## Remarks

The source's claims beyond the statement above. Mehlhorn and Sanders state, as their Theorem 10.5 (p. 196), that Dijkstra's algorithm solves the single-source shortest-path problem for graphs with nonnegative edge costs; its proof (pp. 197–198) shows that every node reachable from $s$ is scanned and that the tentative and true distances agree when a node is scanned.

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)
- [Dijkstra's algorithm for nonnegative edge costs](dijkstra-s-algorithm.md)

## Proof depends on

- [Dijkstra's algorithm scans every reachable node](dijkstra-scans-every-reachable-node.md)
- [A node's tentative distance is its distance when Dijkstra's algorithm scans it](scanned-node-has-its-distance.md)
- [Finite tentative distances are path costs](tentative-distances-are-path-costs.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.3, Theorem 10.5, p. 196, and its proof, pp. 197–198.
- J. Erickson, *Algorithms*, 1st ed., 2019, Sect. 8.6, Theorem 8.5 and its proof, pp. 287–288.
- E. Demaine, J. Ku and J. Solomon, *Lecture 13: Dijkstra's Algorithm*, lecture notes, 6.006 Introduction to Algorithms, Massachusetts Institute of Technology, Spring 2020, p. 3, for the version that starts with every vertex in the queue (p. 2): "Claim: At end of Dijkstra's algorithm, $d(s, v) = \delta(s, v)$ for all $v \in V$".
