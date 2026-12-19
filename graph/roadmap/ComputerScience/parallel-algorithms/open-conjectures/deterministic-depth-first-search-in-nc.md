# Deterministic Depth-First Search (DFS) in NC

Can a depth-first search tree of a given graph from a given root be computed by a deterministic NC algorithm, for undirected graphs and for directed graphs?

**Question.** For an undirected connected graph $G=(V,E)$ and a root $r\in V$, a DFS tree is a spanning tree $T$ of $G$ rooted at $r$ in which every edge of $G$ not in $T$ joins a vertex to one of its ancestors in $T$; equivalently, $T$ is the tree produced by some run of depth-first search from $r$ under some ordering of the adjacency lists. For a directed graph, a DFS tree from $r$ is the tree of parent arcs produced by some run of [depth-first search](../../graph-algorithms/traversal-and-connectivity/depth-first-search/dfs-all.md) from $r$, restricted to the vertices reachable from $r$, under some ordering of the out-adjacency lists. Is there a logspace-uniform family of Boolean circuits of polynomial size and polylogarithmic depth (an algorithm in [NC](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nc.md)) that, given $G$ and $r$, outputs the parent function of some DFS tree, (a) for undirected graphs and (b) for directed graphs? Any DFS tree is acceptable; the circuit need not produce the tree of a prescribed adjacency order.

## Depends on

- [Depth-first search of the whole graph](../../graph-algorithms/traversal-and-connectivity/depth-first-search/dfs-all.md)
- [The class NC](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nc.md)

## Proof depends on

None.

## What would settle it

Deterministic NC circuits that output some DFS tree settle the corresponding case positively. Because the lexicographically first DFS tree is P-complete, a negative answer would have to exploit the freedom in choosing the tree; a proof that computing any DFS tree is P-hard under NC reductions would show the problem is not in NC unless NC $=$ P.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Computing the DFS tree for a fixed adjacency order (lexicographically first DFS) is P-complete (Reif). Aggarwal and Anderson give a randomized NC algorithm for undirected graphs, through a reduction to minimum-weight perfect matching, and Aggarwal, Anderson and Kao extend randomized NC to directed graphs. Deterministic NC algorithms are known for planar undirected graphs (Smith).

## Sources

- J. H. Reif, "Depth-first search is inherently sequential", *Information Processing Letters* 20(5) (1985), doi:10.1016/0020-0190(85)90024-9.
- A. Aggarwal and R. J. Anderson, "A random NC algorithm for depth first search", *Combinatorica* 8(1) (1988).
- A. Aggarwal, R. J. Anderson and M.-Y. Kao, "Parallel depth-first search in general directed graphs", *SIAM Journal on Computing* 19(2) (1990).
- J. R. Smith, "Parallel algorithms for depth-first searches I. Planar graphs", *SIAM Journal on Computing* 15(3) (1986).
