# Noncrossing bistructure has a tree star-graph

This page concerns pairs of RNA secondary structures on one backbone with no crossing arcs and no shared arc endpoints. It asks how the triangles of the loop nerve of such a pair are joined along their edges.

**Setting.** A *bistructure* $B(R,S)$ is a pair of RNA secondary structures $R$ and $S$ (noncrossing arc diagrams) on the same backbone of $n$ vertices. Each structure decomposes into loops (hairpin, interior, multi- and exterior loops), and each loop is regarded as its set of vertices. Let $B = \{L_1, \dots, L_m\}$ be all loops of $R$ and of $S$. The *loop nerve* is the simplicial complex

$$K(B) = \dot{\bigcup_{d \ge 0}} K_d(B), \qquad \{L_{i_0}, \dots, L_{i_d}\} \in K_d(B) \iff \bigcap_{k=0}^d L_{i_k} \ne \varnothing,$$

with topological realization $T(B)$. So its $2$-simplices are the triples of loops with a common vertex, and its edges ($1$-simplices) are the pairs of loops with a common vertex. Here $H_2$ denotes $H_2(T(B))$, the second homology group of $T(B)$.

An $R$-arc $(i,j)$ and an $S$-arc $(r,s)$ *cross* if $i < r < j < s$. An *overlap* is a vertex of degree four in the arc diagram, that is, a vertex that is an endpoint of both an $R$-arc and an $S$-arc.

The graph on $2$-simplices of the loop nerve (the source's *$*$-graph*) is $\Delta(B) = (K_2(B), E)$, where two $2$-simplices $\Delta_1, \Delta_2$ are joined by an edge if and only if $\Delta_1 \cap \Delta_2 \in K_1(B)$, that is, when they share an edge.

**Lemma.** For a bistructure $B(R,S)$, if $B$ has no crossing arcs and no overlaps (vertices of degree four), then $H_2 = 0$ and the graph on $2$-simplices of the loop nerve, joined when they share an edge, is a tree.

## Expansion

Without crossings the loops of $R$ and $S$ intersect in a tree-like pattern of ribbons and filled pieces with no $2$-cycles.

## Sources

- F. W. Huang, C. L. Barrett and C. M. Reidys, "The energy-spectrum of bicompatible sequences", arXiv:1910.00190 (2019), Materials and Methods, Lemma 2, <https://doi.org/10.48550/arXiv.1910.00190>.
