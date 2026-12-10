# An incidence bound for points and unit circles

For $m$ distinct planar points and $\ell$ distinct circles of radius one, the number $I$ of point–circle incidences satisfies

$$I\le C\bigl(m^{2/3}\ell^{2/3}+m+\ell\bigr)$$

for an absolute constant $C$. No general-position assumption is needed. The same bound holds for any subgraph of the incidence graph. In a unit-distance set the incidences with the circles centered at its points count ordered unit pairs.

## Expansion

Statement prerequisites:

- [Ordered and unordered unit-distance counts](../ordered-and-unordered-unit-distance-counts.md), for the ordered count in the last assertion.
- Point–circle incidence means that the point is on the circle, not just inside its disk.

Proof prerequisites:

- Székely's incidence bound for a point–curve family in which any two distinct curves meet at most a fixed number of times and any two distinct input points are together on at most a fixed number of curves. Distinct unit circles meet in at most two points. The possible centers of a unit circle through two distinct points are the common points of the two unit circles centered at those points, so there are also at most two such centers. If the incidence theorem is invoked for arcs, cut each circle at two distinct points outside the input point set. The two resulting arcs contribute exactly once for each original incidence and preserve both pair bounds. Replacing $\ell$ by $2\ell$ changes only the absolute constant.

## Sources

- L. A. Székely, [*Crossing Numbers and Hard Erdős Problems in Discrete Geometry*](https://doi.org/10.1017/S0963548397002976), *Combinatorics, Probability and Computing* 6(3) (1997), 353–358, Theorems 4 and 8.
- OpenAI, [*A power saving for planar unit distances*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-planar-unit-distances-September-23-2026/paper.pdf), Proposition 2.3 and its proof. The preprint permits a logarithmic loss in the incidence estimate it uses; Székely's theorem gives the bound stated here.
