# Crossing component closure is a hollow sphere

This page concerns one crossing component of a pair of RNA secondary structures on one backbone. It asks which topological space the loop nerve of the loops at that component realizes, and what the component adds to the second homology of the loop nerve of the whole pair.

**Setting.** A *bistructure* $B(R,S)$ is a pair of RNA secondary structures $R$ and $S$ (noncrossing arc diagrams) on the same backbone of $n$ vertices. Each structure decomposes into loops (hairpin, interior, multi- and exterior loops), and each loop is regarded as its set of vertices. Each loop has a unique maximal arc, which represents it. Let $B = \{L_1, \dots, L_m\}$ be all loops of $R$ and of $S$. For a set $X \subseteq B$ of loops, the *loop nerve* is the simplicial complex

$$K(X) = \dot{\bigcup_{d \ge 0}} K_d(X), \qquad \{L_{i_0}, \dots, L_{i_d}\} \in K_d(X) \iff L_{i_0}, \dots, L_{i_d} \in X \text{ and } \bigcap_{k=0}^d L_{i_k} \ne \varnothing,$$

with topological realization $T(X)$. Here $H_2$ denotes $H_2(T(B))$, the second homology group of the realization of the loop nerve of all loops of $B$.

An $R$-arc $(i,j)$ and an $S$-arc $(r,s)$ *cross* if $i < r < j < s$. The *line graph* of $B$ has the arcs as vertices and an edge between crossing arcs; a *crossing component* is the arc set of a connected component of the line graph with more than one vertex.

A *substructure* of $B$ is a subset $X \subseteq B$ of loops. The substructure $X^O$ *induced by* a crossing component $O$ is the set of loops represented by the arcs of $O$. The *closure* of $X$ is $\tilde{X} = X \cup X^C$, where $X^C$ is the set of loops in $B \setminus X$ that have nonempty intersection with some loop of $X$.

**Lemma.** In a bistructure $B(R,S)$, the closure of the substructure induced by a crossing component realizes a hollow sphere, contributing exactly $1$ to the rank of $H_2$. That is, for a crossing component $O$, the space $T(\tilde{X}^O)$ is homeomorphic to a hollow sphere.

## Expansion

Each crossing component produces one enclosed $2$-cycle. In Boltzmann sampling of bicompatible sequences, all hardness comes from resolving the spheres, which is done locally by removing a set of loops (for example $S$-arcs) from each crossing component until it has no crossing arcs.

## Sources

- F. W. Huang, C. L. Barrett and C. M. Reidys, "The energy-spectrum of bicompatible sequences", arXiv:1910.00190 (2019), Materials and Methods, Lemma 1, <https://doi.org/10.48550/arXiv.1910.00190>.
