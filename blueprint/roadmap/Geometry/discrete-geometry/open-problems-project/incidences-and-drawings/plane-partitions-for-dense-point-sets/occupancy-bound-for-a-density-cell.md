# Occupancy bound for a cell in the density grid

Let $P$ be an $\alpha$-dense set of $n$ distinct plane points scaled so that its minimum pair distance is $1$. For an integer $k\geq 3\alpha^2$, set $n_0=\lceil12k^2/\alpha^2\rceil$ and suppose $n\geq n_0$. Enclose $P$ in a square of side $\alpha\sqrt n$ divided into $k^2$ congruent square cells. Use grid coordinates with no site on a cell boundary. Each cell contains at most $2\alpha^2n/k^2$ sites.

## Depends on

- [Density of a finite planar point set](density-of-a-planar-point-set.md), normalized to separation $1$.
- A square grid with $k$ cells on each side.

## Proof depends on

- The diameter bound permits the enclosing square. Rotate the grid axes so that no nonzero pair difference is parallel to an axis; each coordinate spread is then strictly smaller than the diameter. There is a nonempty open interval of translations in each coordinate that keep the set inside the square. Excluding the finitely many translations that place a point on a grid line permits the required placement.
- A cell of side $L=\alpha\sqrt n/k$ has a concentric square of side $L+1$ containing the radius-$1/2$ disks centered at its sites. Their interiors are disjoint. Repeating this finite packing in a tiling by copies of the larger square bounds its area fraction by the planar disk-packing density $\pi/(2\sqrt3)$. Hence the number of sites is at most $(2/\sqrt3)(L+1)^2$. Since $L\geq\sqrt{12}$, this is at most $2L^2=2\alpha^2n/k^2$.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §2, p. 9:4, equation (3), the grid placement, and Lemma 8. The packing bound is the equal-disk density bound used there.
