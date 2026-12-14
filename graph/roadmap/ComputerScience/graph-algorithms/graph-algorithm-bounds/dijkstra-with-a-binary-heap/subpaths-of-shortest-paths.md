# Subpaths of shortest paths are shortest paths

Let $G = (V, E)$ and $c$ be as on [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md). If $\langle v_0, v_1, \dots, v_k \rangle$ is a shortest path from $v_0$ to $v_k$ and $0 \le i \le j \le k$, then $\langle v_i, v_{i+1}, \dots, v_j \rangle$ is a shortest path from $v_i$ to $v_j$.

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.1, Exercise 10.2, p. 193 (if a path $pqr$ is a shortest path, then so is $q$).
- J. Erickson, *Algorithms*, 1st ed., 2019, Sect. 8.1, p. 274: "any subpath of a shortest path is itself a shortest path".
- E. Demaine, J. Ku and J. Solomon, *Lecture 11: Weighted Shortest Paths*, lecture notes, 6.006 Introduction to Algorithms, Massachusetts Institute of Technology, Spring 2020, p. 2: "Subpaths of shortest paths are shortest paths (or else could splice in a shorter path)".
