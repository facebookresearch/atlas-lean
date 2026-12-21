# Subtree intersection graph

Let $T$ be a finite nonempty undirected tree and $I$ a finite index set, possibly empty. For each $i\in I$, let $T_i$ be a nonempty subset of the vertex set of $T$ that induces a connected subgraph, and identify this subtree with its vertex set. The **intersection graph** of the family $(T_i)_{i\in I}$ is the simple undirected graph with vertex set $I$ in which distinct vertices $i$ and $j$ are adjacent exactly when $T_i\cap T_j\ne\varnothing$. Distinct indices may name identical subtrees and still give distinct graph vertices. The empty family gives the graph with no vertices.

## Sources

- F. Bouchez, A. Darte, and F. Rastello, “On the Complexity of Spill Everywhere under SSA Form,” *Proceedings of LCTES 2007*, 2007, pp. 103–112; [open author version](https://arxiv.org/html/0710.3642v1), §2, “Perfect graphs,” for adjacency by intersection, and §3, Proof 3.11, for distinct copies of a singleton subtree.
