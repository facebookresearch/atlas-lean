# Signed turn of a simple plane boundary with corners

Traverse a simple closed curve once in the oriented Euclidean plane. Suppose it consists of finitely many regular $C^2$ arcs, each with nonzero velocity up to both ends, and that no two consecutive forward unit tangents are opposite. On a smooth piece count $\int k\,ds$, with curvature signed to the left. At each joint count the principal signed angle in $(-\pi,\pi)$ from the incoming to the outgoing tangent. The last arc meets the first on exactly the same footing: a corner there contributes even if the parameter interval was cut there. These contributions add to a **real** number. It is $2\pi$ if the bounded region is on the left, and $-2\pi$ if it is on the right. A reflex corner is allowed; its turn for the left-interior traversal is negative.

## Depends on

- [Signed bending and the change of tangent angle on an arc](bending-at-arbitrary-speed.md)
- [Simple polygons](../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)

## Proof depends on

- [Interior and exterior of a simple polygon](../../../ComputerScience/computational-geometry/polygons-and-triangulations/jordan-curve-theorem-for-polygons.md)
- [Triangulating a simple polygon](../../../ComputerScience/computational-geometry/polygons-and-triangulations/triangulation-theorem-for-simple-polygons.md)

## Expansion

- A sufficiently fine inscribed polygon, with vertices in traversal order and every joint included, is simple and has the same boundary orientation. Indeed, near each parameter the arc is a graph: choose a projection direction having positive dot product with the tangent, or with both one-sided tangents at a joint. Short chords advance in that projection too. This prevents intersections locally; compactness and injectivity separate pairs a fixed parameter distance apart on the parameter circle. The straight interpolation from each subarc to its chord stays uniformly close and monotone in the same local projections, so it deforms one simple boundary to the other without reversing orientation.
- On a smooth subarc short enough that its tangent directions lie in an angular interval of width less than $\pi$, let $w$ be its forward chord direction and $T_0,T_1$ its endpoint directions. The real turn on the subarc is $\angle(T_0,w)+\angle(w,T_1)$, with signed principal angles. The chord is the integral of positive speeds times those directions, so its direction stays in the same interval. All three angles can be read on a single real branch; this is an equality of increments, not just of rotations.
- At a sampled vertex let $w_-,w_+$ be the successive chord directions, $T_-,T_+$ the one-sided tangents, and $j=\angle(T_-,T_+)$. For sufficiently fine sampling the polygon's signed exterior angle is $\angle(w_-,T_-)+j+\angle(T_+,w_+)$. Indeed $|j|<\pi$ and the two chord errors tend to zero. Keep their combined absolute size below $\pi-|j|$ at each original corner; at added smooth vertices $j=0$ and uniform continuity on each piece gives the same bound. No branch can then change by a full turn.
- The real total on the curved boundary equals the exterior-angle sum of this polygon: sum the subarc formula and regroup by vertices, including the seam. For a left-interior polygon a vertex of interior angle $\beta$ contributes $\pi-\beta$. An $m$-gon has interior-angle sum $(m-2)\pi$ by triangulation, so its exterior sum is $2\pi$. Reversing the traversal negates every contribution and gives $-2\pi$ for the other orientation.

Simplicity enters through the polygon and its interior, not through the angle calculation on a short arc. [Tangent turning number of an immersed loop](tangent-turning-number.md) allows self-intersections and need not give either of these two values. [Hopf’s Umlaufsatz](hopf-umlaufsatz.md) gives the positive smooth unit-speed case with a specified tangent lift.

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, v7, §6C, especially Proposition 6.5, pp. 57–59](https://arxiv.org/pdf/2012.11814v7#page=57), for the cyclic turn and the comparison with an inscribed polygon. Their proof controls the endpoint angles by the [chord lemma, §4B, p. 42](https://arxiv.org/pdf/2012.11814v7#page=42); restricting the tangent directions to a short angular interval gives the real-branch comparison above. See also [Appendix A, §C, Theorem A.13, p. 178](https://arxiv.org/pdf/2012.11814v7#page=178) for the polygon angle sum.
