# Four rich cells with one point inside every transversal triangle

Use the normalized density grid with $k\geq3\alpha^2$, $n\geq\lceil12k^2/\alpha^2\rceil$ and no sites on grid lines. Let $C$ be an absolute constant in the lattice hull vertex bound. If $k>(24C\alpha^2)^3$, there are four distinct rich cells $S_1,S_2,S_3,S_4$ such that for **every** choice of sites $a_i\in P\cap S_i$, $a_4$ is in the interior of the triangle $a_1a_2a_3$.

## Depends on

- [Many cells in the density grid are rich](many-rich-density-cells.md), for the normalized grid and the meaning of rich.
- [Few vertices on the convex hull of an integer-grid set](lattice-hull-vertex-bound.md), for the constant $C$ in the hypothesis.
- Convex hulls and the interior of a nondegenerate triangle.

## Proof depends on

- After rescaling so the grid corners are integer points, the hull of the closed rich cells has at most $Ck^{2/3}$ extreme vertices by the lattice hull bound.
- [A strip between two grid cells meets few cell interiors](two-cell-strip-grid-bound.md). Triangulate the hull by a fan from one extreme vertex. Associate to each extreme vertex a rich cell containing it. For each hull side or fan diagonal, reject all cells whose interiors meet the convex hull of the two associated cells. There are $2v-3$ fan sides and diagonals when there are $v$ hull vertices, so at most $8Ck^{5/3}$ cells are rejected. This is strictly less than the number $k^2/(3\alpha^2)$ guaranteed to be rich.

## Proof sketch

The interior of a rich cell that was not rejected is connected and lies in the hull, without meeting any fan edge. It is therefore in the interior of one fan triangle. The three cells associated to that triangle's vertices are distinct: if two coincided, the triangle would lie in the strip between that cell and the third cell. The interior cell also differs from the three vertex cells because they meet the strips.

Move the three fan vertices to any three chosen sites in their respective cells along straight segments. At every stage each edge remains in its two-cell strip. A point in the interior cell cannot cross any of these edges, so it stays strictly inside the triangle. This holds for all its sites, not just its center or a single choice of the outer sites.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §2, pp. 9:5–9:6, Lemma 10, Claim 12, and equations (5)–(9). Use cell interiors in the strip count; this loses no sites because none are on grid lines.
