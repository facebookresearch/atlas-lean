# Hecht–Ullman: characterizing reducible flow graphs

Reducibility has three equivalent faces: collapsing by the two classical transformations, the absence of a forbidden subgraph, and the agreement of back edges with the dominance relation.

**Theorem (Hecht and Ullman, 1974).** Let $G$ be a flow graph with entry node $s$ from which every node is reachable. The following are equivalent: (i) repeated application of the transformations $T_1$ (removal of a self loop) and $T_2$ (merging a node with its unique predecessor) reduces $G$ to a single node; (ii) $G$ has no subgraph that is a subdivision of the smallest irreducible graph, namely the three-node graph in which two nodes are mutually reachable without either dominating the other; and (iii) for every depth-first spanning tree of $G$, the set of retreating edges (edges whose head is an ancestor of their tail) equals the set of back edges, that is, edges whose head dominates their tail. In particular the partition of edges into back edges and forward edges is independent of the depth-first search used.

## Expansion

A formalization needs flow graphs, dominance, depth-first spanning trees with the classification of edges, and the two transformations. The implication from collapsibility to the absence of the forbidden pattern is proved by showing the pattern survives both transformations; the converse constructs a reduction order by induction on the number of nodes.

The equivalence with the dominance characterization is proved by relating retreating edges of an arbitrary depth-first tree to dominance, using the path lemma for depth-first search.

Key unstated prerequisites needed before this node is ready for formalization:

- The transformations $T_1$ and $T_2$ and the notion of a collapsible flow graph.
- Depth-first spanning trees with the classification of edges into tree, forward, cross and retreating edges.
- The path lemma for depth-first search relating retreating edges to dominance.

## Depends on

- [Back edges and natural loops](back-edges-and-natural-loops.md)
- [Dominance and static single assignment form](../dominance-and-static-single-assignment-form.md)

## Proof depends on

- [Back edges and natural loops](back-edges-and-natural-loops.md)
- [Running time of the Lengauer–Tarjan algorithm](running-time-of-the-lengauer-tarjan-algorithm.md)
- [Dominance and static single assignment form](../dominance-and-static-single-assignment-form.md)

## Sources

- M. S. Hecht and J. D. Ullman, Characterizations of reducible flow graphs, Journal of the ACM 21(3) (1974), 367–375, [https://doi.org/10.1145/321832.321835](https://doi.org/10.1145/321832.321835) (main theorems).
