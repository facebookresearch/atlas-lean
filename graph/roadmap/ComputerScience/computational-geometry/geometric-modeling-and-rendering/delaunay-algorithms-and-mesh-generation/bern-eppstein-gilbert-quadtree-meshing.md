# Bern–Eppstein–Gilbert provably good quadtree meshing

Quadtree meshing triangulates any planar point set, and any polygonal domain whose input angles are at least a fixed β, with Steiner points so that the aspect ratio is bounded and the size is within a constant factor of optimal; in domains, angles below 18.4° occur only where the input forces them.

**Theorem (Bern, Eppstein and Gilbert, 1994).** For a triangle $abc$ let its *aspect ratio* $A(abc)$ be the length of its longest side divided by the altitude onto that side (so $1/\sin\theta \le A(abc) \le 2/\sin\theta$ for its smallest angle $\theta$); for a triangulation $T$ let $A(T)$ be the largest aspect ratio of its triangles and $|T|$ its number of vertices.

(a) *Point sets.* For every finite set $X \subset \mathbb{R}^2$ with $|X| \ge 2$ there is a triangulation $QT(X)$ of a square containing $X$ that has every point of $X$ as a vertex and satisfies $A(QT(X)) \le 4$, and for every $\alpha \ge 4$ there is a constant $c_\alpha$, independent of $X$, such that $|QT(X)| \le c_\alpha\, \mathrm{OPT}_\alpha(X)$, where $\mathrm{OPT}_\alpha(X)$ is the least number of vertices of a triangulation of a convex polygon having every point of $X$ as a vertex and aspect ratio at most $\alpha$. Moreover, $X$ has a triangulation with every point of $X$ as a vertex, no obtuse angle, aspect ratio at most $2$, and $O(|QT(X)|)$ vertices.

(b) *Polygonal domains.* Fix $\beta$ with $0 < \beta \le \pi/2$. Let $P$ be a closed connected region of the plane bounded by finitely many pairwise disjoint polygons, of which those bounding holes may degenerate to polygonal paths or single points, such that every *interior angle* of $P$ (the angle at a vertex of $\partial P$ facing the interior of $P$) is at least $\beta$. A triangulation of $P$ (triangles covering $P$ and contained in it) *respects* $P$ if every vertex of $\partial P$ is one of its vertices and every edge of $\partial P$ is a union of its edges. Then there is a triangulation $QT(P)$ respecting $P$ all of whose angles are at least $\min\{18.4^\circ, \beta\}$ and with $A(QT(P)) \le \max\{5, 1/\sin\beta\}$; and for every $\alpha \ge \max\{5, 1/\sin\beta\}$ there is a constant $c_{\alpha,\beta}$, independent of $P$, such that $|QT(P)| \le c_{\alpha,\beta}\,\mathrm{OPT}_\alpha(P)$, the least number of vertices of a triangulation respecting $P$ with aspect ratio at most $\alpha$.

No angle bound independent of the input is possible in (b): if $P$ has an interior angle $\beta' < \pi$ at a vertex $v$, the triangles of any triangulation respecting $P$ that are incident to $v$ inside that angle subdivide it, so one of them has an angle at most $\beta'$ at $v$. This is why the guarantee is $\min\{18.4^\circ, \beta\}$: new angles are at least $18.4^\circ$, and input angles smaller than that are retained. Since a triangulation with $V \ge 3$ vertices has between $V/3$ and $2V$ triangles, the size comparisons hold equally for numbers of triangles, with adjusted constants.

## Expansion

For point sets the algorithm builds a quadtree from a root square of side comparable to the diameter of $X$, splitting every *crowded* box (one containing two points of $X$, or a point whose nearest neighbour is within $2\sqrt2$ box sides, or one with a split extended neighbour) and enforcing balance, so every occupied leaf is surrounded by eight leaves of its size; it then warps the box corner nearest each input point onto that point and triangulates each leaf by a fixed pattern. A case analysis gives $A(QT(X)) \le 4$. The counting lemma bounds the number of crowded boxes by a linear term plus $O(\log R(abc))$ per triangle $abc$ of the Delaunay triangulation, $R$ the ratio of longest to shortest side. For any triangulation $T$ of a convex polygon with vertex set $Y \supseteq X$, the max-min angle property of the Delaunay triangulation of $Y$ and the monotonicity $|QT(X)| \le |QT(Y)|$ (for a suitably aligned root box) give $|QT(X)| = O(|T| \log A(T))$; for $A(T) \le \alpha$ with $\alpha$ constant this is the size bound. The nonobtuse version refines the leaves around warped points by explicit local patterns.

For domains with no acute interior angle, crowding is measured by the geodesic distance to the nearest *foreign* boundary point (one on another boundary component or separated by at least two boundary vertices), the quadtree is warped onto vertices and edges of $\partial P$, and a case analysis gives aspect ratio at most $5$ and angles at least $18.4^\circ$; comparison with the constrained Delaunay triangulation of $\partial P$ inside $P$ gives size $O(|T|\,A(T))$ for every triangulation $T$ respecting $P$. An acute interior angle at $v$ is handled by cutting off the largest isosceles triangle with apex $v$ fitting in the nine boxes around $v$, meshing the rest as before, and triangulating the cut-off triangle by layered strips compatible with its subdivided base; this keeps all new angles bounded and costs $O(1)$ boxes per cut, with constants depending on $\beta$. The source also gives algorithms that compute these triangulations in $O(n\log n + k)$ time for input size $n$ and output size $k$.

Key unstated prerequisites needed before this node is ready for formalization:

- Quadtrees, the balance condition, and warping of box corners onto input features
- Aspect ratio versus smallest angle of a triangle, and the max-min angle property of the Delaunay triangulation
- The constrained Delaunay triangulation of a polygonal domain, used as the size reference
- Packing bounds for quadtree boxes

## Depends on

- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)
- [Packing lemma for quadtree cells](../../well-separated-pair-decompositions/packing-lemma-for-quadtree-cells.md)
- [Diagonals and triangulations of a simple polygon](../../polygons-and-triangulations/diagonals-and-triangulations-of-a-simple-polygon.md)

## Proof depends on

- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)
- [Packing lemma for quadtree cells](../../well-separated-pair-decompositions/packing-lemma-for-quadtree-cells.md)
- [Diagonals and triangulations of a simple polygon](../../polygons-and-triangulations/diagonals-and-triangulations-of-a-simple-polygon.md)
- [The Delaunay triangulation maximizes the angle sequence](../../delaunay-triangulations/the-delaunay-triangulation-maximizes-the-angle-sequence.md)
- [Existence of constrained Delaunay triangulations](../../delaunay-triangulations/existence-of-constrained-delaunay-triangulations.md)

## Sources

- M. Bern, D. Eppstein and J. Gilbert, "Provably good mesh generation", *Journal of Computer and System Sciences* 48(3) (1994), 384–409, [https://doi.org/10.1016/s0022-0000(05)80059-5](https://doi.org/10.1016/s0022-0000%2805%2980059-5) (Section 2, Theorem 1 and Corollary 1; Section 3, Theorem 2; Section 5.2, Theorem 8 and Corollary 4).
