# A convex polyhedron without a Hamiltonian path in its edge graph

There is a three-dimensional convex polytope with 14 vertices such that every simple path in its 1-skeleton visits at most 13 vertices. In particular, its 1-skeleton has no Hamiltonian path. Here the 1-skeleton is the graph of the original vertices and edges, not a graph obtained by subdividing facets.

## Depends on

- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md)
- [Face of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/is-face.md): vertices and edges are the zero- and one-dimensional faces.
- [Graph with a Hamiltonian path](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-path.md)

## Proof depends on

The convex realization of Brown's specified graph $G_4$ as the full 1-skeleton, by the bipyramid truncation in Brown, §3 and Figure 2, is the geometric prerequisite.

## Proof

Brown's graph $G_k$ has vertices $a,e,b_i,c_i,d_i$ for $1\le i\le k$, with the subscripts taken cyclically. Its edges, for each $i$, join $a$ to $b_i,c_i$; $e$ to $d_i,c_i$; $c_i$ to $c_{i+1}$; and each of $b_i,d_i$ to both $c_i$ and $c_{i+1}$. Brown realizes this graph by appropriately truncating a bipyramid with regular $2k$-gon base; Figure 2 depicts the truncation of the top half for $k=4$.

Color $a,e,c_i$ black and $b_i,d_i$ white. The $2k$ white vertices form an independent set. Along any simple path, each gap between successive white vertices contains a black vertex, and distinct gaps use distinct vertices. There are at most $k+2$ black vertices on the path, so there are at most $k+3$ white ones. This bounds the path by $2k+5$ vertices out of $3k+2$. Taking $k=4$ gives the bound of 13 out of 14.

## Expansion

Expand the convex realization of $G_4$, including that the resulting polytope has exactly the indicated vertex and edge incidences. The path bound then uses only the independence and count of the two vertex classes.

## Sources

- Thomas A. Brown, [*Simple paths on convex polyhedra*](https://msp.org/pjm/1961/11-4/pjm-v11-n4-p04-s.pdf), *Pacific J. Math.* 11(4) (1961), 1211–1214, introduction and §3, especially pp. 1212–1213 and Figures 1–2.
