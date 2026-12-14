# Finite tentative distances are path costs

Let $G = (V, E)$, $c$ and $s$ be as on [Tentative distances and edge relaxation](edge-relaxation.md). Start from the initial tentative distances of that page and relax any finite sequence of edges of $G$, with repetitions allowed. Afterwards, for every node $v$ with $d[v] < +\infty$ there is a path from $s$ to $v$ of cost $d[v]$; hence $d[v] \ge \mu(s, v)$ for every node $v$.

## Depends on

- [Shortest-path distance in a directed graph with edge costs](shortest-path-distance.md)
- [Tentative distances and edge relaxation](edge-relaxation.md)

## Sources

- K. Mehlhorn and P. Sanders, *Algorithms and Data Structures: The Basic Toolbox*, Springer, 2008: Sect. 10.1, Lemma 10.2 and its proof, p. 194, and the consequence that $d[v]$ cannot go below $\mu(v)$, pp. 194–195.
- E. Demaine, J. Ku and J. Solomon, *Lecture 11: Weighted Shortest Paths*, lecture notes, 6.006 Introduction to Algorithms, Massachusetts Institute of Technology, Spring 2020, p. 3: "Claim: Relaxation is safe: maintains that each $d(s, v)$ is weight of a path to $v$ (or $\infty$) $\forall v \in V$".
