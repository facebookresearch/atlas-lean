# Few vertices on the convex hull of an integer-grid set

For every integer $k\geq1$ and every subset of $\{0,\ldots,k\}^2$, the convex hull has at most $Ck^{2/3}$ vertices for an absolute constant $C$. Only extreme points are counted as vertices; intermediate lattice points lying on a straight hull edge do not count. The bound applies also if the hull is a point or a segment.

## Depends on

- The integer lattice, the convex hull, and the extreme vertices of a polygon.

## Proof depends on

- For a nondegenerate hull, the directed successive edge vectors are nonzero integer pairs with distinct directions after collinear intermediate vertices are omitted. Their total length in the $\ell_1$ norm is twice the horizontal span plus twice the vertical span, hence at most $4k$. This follows by following the monotone chains in each coordinate around a convex polygon.
- For $r=k^{1/3}$, there are at most $(2\lfloor r\rfloor+1)^2\leq9r^2$ integer pairs of max norm at most $r$. The remaining edges each have $\ell_1$ length greater than $r$, so their number is at most $4k/r$. This proves the order of growth without needing the sharper constant cited in the source.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §2, p. 9:5, the lattice polygon bound used in the proof of Lemma 10 (references [16], Exercise 2, and [6] there).
