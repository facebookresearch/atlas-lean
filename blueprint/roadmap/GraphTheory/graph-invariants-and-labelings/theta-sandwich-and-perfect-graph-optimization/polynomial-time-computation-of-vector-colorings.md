# Polynomial-time computation of vector colorings

This page is about solving the vector coloring relaxation of graph coloring. It asks how fast a vector coloring can be found when one is known to exist, allowing a small loss in the parameter.

Let $G$ be a graph with $n$ vertices. For a real number $k \ge 1$, a vector $k$-coloring of $G$ assigns to each vertex $v$ a unit vector $u_v \in \mathbb{R}^n$ such that $\langle u_v, u_w \rangle \le -1/(k-1)$ whenever $v$ and $w$ are adjacent. The graph $G$ is vector $k$-colorable if it has a vector $k$-coloring. Let $\varepsilon$ be a positive real number.

**Lemma.** For every $\varepsilon > 0$, a vector $(k + \varepsilon)$-coloring of a vector $k$-colorable graph can be computed in time polynomial in $n$ and $\log(1/\varepsilon)$, and the time is also polynomial in $k$.

## Depends on

- [Vector colorings and the vector chromatic number](vector-colorings-and-vector-chromatic-number.md)

## Proof depends on

None.

## Sources

- D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite Programming", Journal of the ACM 45 (1998), arXiv:cs/9812008, Lemma lem:findit (section on solving the vector coloring relaxation).
