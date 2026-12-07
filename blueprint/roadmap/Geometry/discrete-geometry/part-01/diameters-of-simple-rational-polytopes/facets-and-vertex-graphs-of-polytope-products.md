# Facets and vertex graphs of polytope products

Let $P$ and $Q$ be positive-dimensional convex polytopes in their affine hulls. Write $f(P)$ and $f(Q)$ for their numbers of facets, and $G(P)$ and $G(Q)$ for their ordinary vertex graphs, with an edge for each one-dimensional face.

The facets of $P\times Q$ are exactly $F\times Q$ for facets $F$ of $P$, and $P\times E$ for facets $E$ of $Q$. In particular,

$$
f(P\times Q)=f(P)+f(Q).
$$

The ordinary vertex graph of $P\times Q$ is the Cartesian product $G(P)\mathbin{\square}G(Q)$. Its vertices are pairs of vertices of the factors. Two such pairs are adjacent precisely when one coordinate agrees and the other two coordinates are adjacent in their factor's graph.

## Depends on

- [The polytope model](../../../convex-geometry/linear-programming/simplex-algorithm.md).
- [Ordinary vertex graph](face-move-graph.md): the case $m=1$.

## Proof depends on

- The facets of each factor and the description of the boundary of a Cartesian product in its affine hull, as used in the proof of Korotov and Vatne's Theorem 1.
- The graph Cartesian product and its adjacency rule, as given at the start of Section 2 of Pfeifle, Pilaud and Santos.

## Sources

- Sergey Korotov and Jon Eivind Vatne, “On dihedral angle sums and number of facets for product polytopes,” *Journal of Geometry* 115 (2024), article 34, Section 2, Theorem 1, equations (2) and (4), <https://doi.org/10.1007/s00022-024-00732-7>.
- Julian Pfeifle, Vincent Pilaud and Francisco Santos, “Polytopality and Cartesian products of graphs,” *Israel Journal of Mathematics* 192 (2012), 121–141, opening of Section 2, <https://doi.org/10.1007/s11856-012-0049-5>. See also [the authors' copy](https://www.ub.edu/comb/vincentpilaud/documents/publications/PfeiflePilaudSantos_PolytopalRealizationsProducts_IJM.pdf).
