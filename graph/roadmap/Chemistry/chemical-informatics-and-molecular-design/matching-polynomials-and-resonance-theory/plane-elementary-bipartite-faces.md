# Zhang-Zhang Plane Elementary Bipartite Graph Theorem

A $2$-connected plane bipartite graph is elementary exactly when the boundary of every face, including the outer face, is a nice cycle, one whose deletion leaves a perfectly matchable graph.

Let $G$ be a finite $2$-connected plane bipartite graph with at least $3$ vertices, so that the boundary of every face of $G$ (including the unbounded face) is a cycle. A cycle $C$ of $G$ is nice if $G-V(C)$ has a perfect matching, where the graph with no vertices counts as having one. The graph $G$ is elementary if it has a perfect matching and every edge of $G$ belongs to some perfect matching (for connected bipartite graphs this is equivalent to the allowed edges forming a connected spanning subgraph).

Theorem. $G$ is elementary if and only if the boundary of each face of $G$, including the outer face, is a nice cycle.

In particular a benzenoid graph is normal (it has a Kekule structure and no fixed bonds, that is, every edge lies in some but not every Kekule structure) if and only if its perimeter and every hexagon are nice cycles.

## Context

Nice face boundaries are resonant rings, cycles that are alternating in some Kekule structure, so the theorem characterizes molecular graphs without fixed single or double bonds by local resonance of every ring. It is a basic tool for Clar theory, resonance graphs and forcing problems on benzenoids.

## Depends on

None.

## Proof depends on

None.

## Expansion

The reverse direction is direct: each edge $e$ lies on some face boundary $C$; since $C$ is a nice even cycle, the perfect matching of $C$ containing $e$ together with a perfect matching of $G-V(C)$ is a perfect matching of $G$ containing $e$. The forward direction uses a bipartite ear decomposition of the elementary graph $G$ (Hetyei's theorem), refined to a planar ear decomposition in which each ear adds exactly one new face, together with the fact that $G-a-b$ has a perfect matching for elementary bipartite $G$ and $a,b$ in opposite colour classes; induction over the ears shows that each face boundary, and finally the outer boundary, admits a perfect matching of the complement. For benzenoids the corollary uses that a connected bipartite graph has no fixed bonds exactly when it is elementary. Prerequisites: face boundaries of $2$-connected plane graphs, nice cycles and alternating cycles, Hetyei's ear decomposition with its planar refinement, the two-vertex deletion lemma for elementary bipartite graphs, and the induction over faces.

## Sources

- H. Zhang, F. Zhang, Plane elementary bipartite graphs, Discrete Applied Mathematics 105 (2000) 291-311. [doi:10.1016/S0166-218X(00)00204-3](https://doi.org/10.1016/S0166-218X%2800%2900204-3)
