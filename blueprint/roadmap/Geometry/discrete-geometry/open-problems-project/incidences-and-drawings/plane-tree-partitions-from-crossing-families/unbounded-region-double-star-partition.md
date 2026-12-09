# One representative per unbounded region gives a double-star partition

Let $p\geq1$ and let $L$ be a set of $p$ pairwise nonparallel lines. Choose exactly one site in each open unbounded region of the arrangement and no other sites, with the selected sites in general position. The complete geometric graph on these $2p$ sites has an edge partition into $p$ plane spanning double stars. Each tree joins two centers on opposite sides of one line and has $p-1$ leaves assigned to each center; in particular the trees are pairwise isomorphic as graphs.

## Depends on

- [A line separates the two stars of a plane double star](line-separated-double-star.md), for the specified plane spanning trees.
- A finite line arrangement and its open unbounded regions.

## Proof depends on

- Bose, Hurtado, Rivera-Campo and Wood, proof of Theorem 9: take a circle $C$ with the sites and all intersections of lines in its interior. The lines cut $C$ into $2p$ consecutive arcs $C_0,\ldots,C_{2p-1}$, each in the region of one site; label the lines $L_0,\ldots,L_{p-1}$ so that $C_i$ and $C_{i+p}$ run clockwise from $C\cap L_i$ to $C\cap L_{(i+1)\bmod p}$.
- Index the sites by these arcs in the same cyclic order, starting with the arc immediately after the first intersection with $L_0$. Pair site $i$ with site $i+p$ for $0\leq i<p$, and use $L_i$ to separate their stars. Each side of $L_i$ contains $p$ sites, so each of the two centers has $p-1$ leaves apart from the root edge.
- [Opposite-quadrant roots give edge-disjoint double stars](double-stars-from-opposite-quadrants.md). For $i<j<p$, the four center arcs immediately after the first $L_i,L_j$ and the second $L_i,L_j$ intersections lie in the four distinct regions of those two lines. Their trees have disjoint edges. The $p$ spanning trees have $p(2p-1)=\binom{2p}{2}$ edges in total, so together they cover the complete graph.

## Sources

- P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, [*Partitions of complete geometric graphs into plane trees*](https://doi.org/10.1016/j.comgeo.2005.08.006), *Computational Geometry* 34 (2006), 116–125. Theorem 9, its proof, and Figure 8 ([author copy](https://dccg.upc.edu/people/ferran/GeometricTreePartitionRevisedFinal.pdf), pp. 9–12).
