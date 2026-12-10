# Second homology rank equals crossing components

This page concerns the loop nerve of a pair of RNA secondary structures on one backbone. It asks how the rank of the second homology group of this nerve relates to the way the arcs of the two structures cross each other.

**Setting.** A *bistructure* $B(R,S)$ is a pair of RNA secondary structures $R$ and $S$ (noncrossing arc diagrams) on the same backbone of $n$ vertices. Each structure decomposes into loops (hairpin, interior, multi- and exterior loops), and each loop is regarded as its set of vertices. Let $B = \{L_1, \dots, L_m\}$ be all loops of $R$ and of $S$. The *loop nerve* is the simplicial complex

$$K(B) = \dot{\bigcup_{d \ge 0}} K_d(B), \qquad \{L_{i_0}, \dots, L_{i_d}\} \in K_d(B) \iff \bigcap_{k=0}^d L_{i_k} \ne \varnothing,$$

with topological realization $T(B)$. Its second homology group $H_2(T(B))$ is free abelian, and $r_2(B)$ denotes its rank.

An $R$-arc $(i,j)$ and an $S$-arc $(r,s)$ *cross* if $i < r < j < s$. The *line graph* of $B$ has the arcs as vertices and an edge between crossing arcs; a *crossing component* is the arc set of a connected component of the line graph with more than one vertex.

**Theorem.** If the bistructure $B(R,S)$ has $r$ crossing components, then $r_2(B) = r$.

## Expansion

Overlaps, where an $R$-arc and an $S$-arc share an endpoint, correspond to filled tetrahedra; splitting such a vertex into two adjacent vertices without creating a crossing removes one edge of the tetrahedron and leaves $r_2$ unchanged, so one may assume there are none. Without crossings the loops of $R$ and $S$ intersect in a tree-like pattern of ribbons and filled pieces with no $2$-cycles. Each crossing component produces one enclosed $2$-cycle.

## Sources

- F. W. Huang, C. L. Barrett and C. M. Reidys, "The energy-spectrum of bicompatible sequences", arXiv:1910.00190 (2019), Materials and Methods, Theorem 1, <https://doi.org/10.48550/arXiv.1910.00190>.
