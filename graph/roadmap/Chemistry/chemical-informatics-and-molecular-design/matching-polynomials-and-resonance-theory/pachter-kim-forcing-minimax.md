# Pachter-Kim Forcing Number Minimax Theorem

For a perfect matching of a planar bipartite graph, the smallest subset of the matching that no other perfect matching contains has the same size as a largest family of disjoint alternating cycles.

Let $G$ be a finite planar bipartite graph and $M$ a perfect matching of $G$. A set $S\subseteq M$ is a forcing set for $M$ if $M$ is the only perfect matching of $G$ that contains $S$; the forcing number $f(G,M)$ is the minimum size of a forcing set. A cycle $C$ of $G$ is $M$-alternating if its edges lie alternately in $M$ and in $E(G)\setminus M$. Let $c(M)$ be the maximum number of pairwise vertex-disjoint $M$-alternating cycles in $G$ (with $c(M)=0$ if there are none).

Theorem. For every finite planar bipartite graph $G$ and every perfect matching $M$ of $G$,

$$
f(G,M)=c(M).
$$

In particular $M$ is the unique perfect matching of $G$ if and only if $G$ has no $M$-alternating cycle, if and only if $f(G,M)=0$.

## Context

For a Kekule structure of a benzenoid the forcing number, also called the innate degree of freedom, measures how many double bonds must be fixed to determine the whole structure, and it enters resonance-theoretic models of stability. The minimax theorem turns this into a packing problem for conjugated circuits.

## Depends on

None.

## Proof depends on

None.

## Expansion

A set $S\subseteq M$ is forcing if and only if every $M$-alternating cycle contains an edge of $S$, because switching $M$ along an alternating cycle avoiding $S$ produces another perfect matching containing $S$, and conversely two perfect matchings differ by disjoint alternating cycles; this already gives $f\ge c$. Orient $G$ so that edges of $M$ go from one colour class to the other and all other edges go back; then $M$-alternating cycles are exactly directed cycles, each vertex has a unique out-arc or a unique in-arc in $M$, so feedback arc sets may be taken inside $M$ and arc-disjoint directed cycles are vertex-disjoint. Planar duality converts minimum feedback arc sets and maximum packings of arc-disjoint directed cycles into minimum dijoins and maximum packings of disjoint directed cuts, where the Lucchesi-Younger theorem gives equality. Prerequisites: the symmetric-difference lemma for perfect matchings, the forcing-set characterization, the orientation encoding, directed planar duality, and the Lucchesi-Younger theorem.

## Sources

- L. Pachter, P. Kim, Forcing matchings on square grids, Discrete Mathematics 190 (1998) 287-294. [doi:10.1016/S0012-365X(97)00266-5](https://doi.org/10.1016/S0012-365X%2897%2900266-5)
- F. Harary, D. J. Klein, T. P. Zivkovic, Graphical properties of polyhexes: perfect matching vector and forcing, Journal of Mathematical Chemistry 6 (1991) 295-306. [doi:10.1007/BF01192587](https://doi.org/10.1007/BF01192587)
