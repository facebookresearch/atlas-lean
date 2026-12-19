# A graph has a junction tree of its maximal cliques if and only if it is chordal

The maximal cliques of a finite graph can be arranged in a junction tree exactly when the graph is chordal; chordal graphs are also exactly the intersection graphs of subtrees of a tree.

**Theorem (Gavril, Buneman, Walter).** Let $G=(V,E)$ be a finite simple undirected graph with $V\neq\varnothing$ and let $\mathcal C$ be its set of maximal cliques. The following are equivalent.

1. $G$ is chordal: every cycle of length at least $4$ has an edge between two non-consecutive vertices of the cycle.
2. There is a tree $T$ with vertex set $\mathcal C$ having the running-intersection property: for all $C,C'\in\mathcal C$, every clique on the $T$-path from $C$ to $C'$ contains $C\cap C'$.
3. There are a tree $T'$ and subtrees $(T'_v)_{v\in V}$ of $T'$ such that $\{u,v\}\in E$ if and only if $T'_u$ and $T'_v$ share a node.

For a disconnected chordal graph one joins junction trees of the components by arbitrary edges, whose separators are empty.

## Expansion

From 2 to 3 take $T'=T$ and $T'_v$ the cliques containing $v$, which are connected by running intersection. From 3 to 1 a chordless cycle would give subtrees whose pairwise intersections form a cycle in a tree. From 1 to 2 one uses a perfect elimination ordering of a chordal graph and attaches each new clique to an earlier clique containing its separator, or takes a maximum-weight spanning tree of the clique graph with weights $|C\cap C'|$. A good expansion adds pages for perfect elimination orderings, clique graphs and the maximum-weight spanning tree characterization.

## Depends on

- [Tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)

## Proof depends on

- [Tree-decomposition](../../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)
- [Induced width of an ordering](../../probabilistic-graphical-models/induced-width-of-an-ordering.md)

## Sources

- F. Gavril, *The intersection graphs of subtrees in trees are exactly the chordal graphs*, Journal of Combinatorial Theory Series B 16(1):47-56, 1974. Theorem 3. <https://doi.org/10.1016/0095-8956(74)90094-X>
- J. R. S. Blair, B. Peyton, *An introduction to chordal graphs and clique trees*, Graph Theory and Sparse Matrix Computation, IMA Volumes in Mathematics and its Applications 56, Springer, pp. 1-29, 1993. Section 3 (clique trees and the running-intersection property). <https://doi.org/10.1007/978-1-4613-8369-7_1>
