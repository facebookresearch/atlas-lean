# Shortest-path distances do not decrease along a shortest path

Let $G = (V, E)$ and $c$ be as on [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md), with $c(e) \ge 0$ for every edge $e$, and let $s \in V$. If $u$ is a node of a shortest path from $s$ to $v$, then $\mu(s, u) \le \mu(s, v)$.

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)

## Proof depends on

- [Subpaths of shortest paths are shortest paths](subpaths-of-shortest-paths.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.3, p. 196, second paragraph (along a shortest path the shortest-path distances do not decrease).
- E. Demaine, J. Ku and J. Solomon, *Lecture 13: Dijkstra's Algorithm*, lecture notes, 6.006 Introduction to Algorithms, Massachusetts Institute of Technology, Spring 2020, p. 1: "Observation 1: If weights non-negative, monotonic distance increase along shortest paths", "i.e., if vertex $u$ appears on a shortest path from $s$ to $v$, then $\delta(s, u) \le \delta(s, v)$".
