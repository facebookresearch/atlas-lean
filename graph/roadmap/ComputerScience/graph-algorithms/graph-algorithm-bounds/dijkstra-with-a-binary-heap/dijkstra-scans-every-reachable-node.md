# Dijkstra's algorithm scans every reachable node

Let $G = (V, E)$, $c$ and $s$ be as on [Dijkstra's algorithm for nonnegative edge costs](dijkstra-s-algorithm.md), with $c(e) \ge 0$ for every edge $e$. In every run of Dijkstra's algorithm, every node reachable from $s$ is scanned.

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)
- [Dijkstra's algorithm for nonnegative edge costs](dijkstra-s-algorithm.md)

## Proof depends on

- [Shortest paths exist when edge costs are nonnegative](shortest-paths-exist-for-nonnegative-costs.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.3, proof of Theorem 10.5, first step, p. 197.
