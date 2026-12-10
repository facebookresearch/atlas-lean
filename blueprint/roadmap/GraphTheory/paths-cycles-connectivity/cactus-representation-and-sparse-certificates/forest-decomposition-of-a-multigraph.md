# Forest decomposition of a multigraph

This page fixes the greedy way to split the edges of an undirected multigraph into a sequence of forests. It also fixes the notation for the union of the first $k$ forests, which is the subgraph used to build sparse edge-connectivity certificates.

Let $G = (V, E)$ be an undirected multigraph and $k \ge 1$ an integer. A *forest* is a graph with no cycle, and a loop or a pair of parallel edges counts as a cycle. A *spanning forest* of $G$ is a forest with vertex set $V$ whose edges are edges of $G$. It is *maximal* if no other edge of $G$ can be added to it without making a cycle. Equivalently, each of its components has the same vertex set as a component of $G$. For a subgraph $F$, $E(F)$ is its edge set. For a set $X$ of edges, $G - X$ is the multigraph $(V, E \setminus X)$. A union $F_1 \cup \dots \cup F_k$ of spanning subgraphs is the graph with vertex set $V$ and edge set $E(F_1) \cup \dots \cup E(F_k)$.

**Definition.** A *forest decomposition* of $G$ is a sequence $F_1, F_2, \dots$ of edge-disjoint forests where $F_1$ is a maximal spanning forest of $G$ and $F_i$ is a maximal spanning forest of $G - (E(F_1) \cup \dots \cup E(F_{i-1}))$; write $G_k = F_1 \cup \dots \cup F_k$.

## Depends on

- [Spanning forest of an input graph](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/kruskal-s-algorithm/is-spanning-forest.md)

## Proof depends on

None.

## Sources

- Hiroshi Nagamochi, Toshihide Ibaraki, "A Linear-Time Algorithm for Finding a Sparse k-Connected Spanning Subgraph of a k-Connected Graph", Algorithmica (1992).
- K. Kawarabayashi, M. Thorup, "Deterministic Edge Connectivity in Near-Linear Time", arXiv:1411.5123v5, Section 6.2 (maximal forest decomposition).
- D. Panigrahi, Duke COMPSCI 590.1 Graph Algorithms, Lecture 7 (2015), Definition 4 (greedy spanning forest packing).
