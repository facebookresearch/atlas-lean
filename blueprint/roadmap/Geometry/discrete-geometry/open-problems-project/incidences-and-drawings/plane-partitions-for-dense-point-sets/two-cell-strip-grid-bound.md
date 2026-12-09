# A strip between two grid cells meets few cell interiors

In a square divided into $k$ by $k$ congruent square cells, let $S$ and $T$ be the closures of two cells. The convex hull of $S\cup T$ meets the interiors of at most $4k$ grid cells. Boundary-only contacts are not counted.

## Depends on

- The convex hull of two congruent parallel squares and the row and column decomposition of the grid.

## Proof depends on

- Rescale to unit cells. The hull is the sum of $S$ and the segment of translation vectors from $0$ to the translation from $S$ to $T$. If the translation’s horizontal component is at least as large in absolute value as its vertical component, then in any one unit column the horizontal components of the admissible translation vectors span at most $2$. Their vertical components also span at most $2$. Adding the vertical span $1$ of $S$ gives a vertical interval of length at most $3$, which meets at most four open unit row intervals. Sum over the $k$ columns. If the translation is more vertical, interchange rows and columns; a zero translation stays in one cell.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §2, p. 9:6, Claim 12 and its per-strip cell estimate.
