# Ruppert's Delaunay refinement guarantee

For planar straight-line graphs whose segments meet at angles of at least 90 degrees, Ruppert's Delaunay refinement terminates for every angle threshold below arcsin(1/(2√2)), about 20.7°, and outputs a conforming Delaunay triangulation with no smaller angle, of size within a constant factor of optimal.

**Theorem (Ruppert, 1995).** Let $X$ be a planar straight-line graph: a finite set of *input vertices*, at least two of them, and a finite set of closed *segments* with endpoints among them, any two of which meet at most in a common endpoint and none of which contains an input vertex in its relative interior (isolated vertices and dangling segments are allowed). Assume that any two segments with a common endpoint form an angle of at least $90^\circ$. Fix $\alpha$ with $0 < \alpha < \arcsin\frac{1}{2\sqrt2} \approx 20.7^\circ$.

*Algorithm.* Let $B$ be the square of side $3\,\mathrm{span}(X)$ concentric with the axis-parallel bounding box of $X$, where $\mathrm{span}(X)$ is the larger side of that box, and add its four sides to the segments. Maintain a vertex set $V$ (initially the input vertices and the corners of $B$), a set of *subsegments* (initially the segments) and a Delaunay triangulation $DT(V)$, cocircular ties broken arbitrarily. A subsegment $s$ is *encroached* if some vertex of $V$ other than its endpoints lies in the closed disk with diameter $s$. Repeat: while some subsegment is encroached, split one at its midpoint (the midpoint joins $V$ and $s$ is replaced by its halves); then, if some triangle of $DT(V)$ has an angle smaller than $\alpha$, let $c$ be its circumcentre: if $c$ encroaches subsegments, split all of them, and otherwise add $c$ to $V$. Stop when no subsegment is encroached and no angle is smaller than $\alpha$. Let $\mathrm{lfs}(x)$ be the radius of the smallest disk centred at $x$ meeting two non-incident vertices or segments of $X$ together with the sides of $B$. Then:

(i) the algorithm terminates, for every choice of the order of operations, and there is a constant $c_\alpha > 0$ depending only on $\alpha$ such that every output vertex $p$ is at distance at least $c_\alpha\,\mathrm{lfs}(p)$ from every other output vertex;

(ii) the output $DT(V)$ is a Delaunay triangulation of $V$ covering $B$, all of whose angles are at least $\alpha$, in which every segment of $X$ and every side of $B$ is a union of edges (a *conforming* Delaunay triangulation: segments are subdivided by Steiner points, not imposed as constraints), and it has at most $C_1 \int_B \mathrm{lfs}(x)^{-2}\,dx$ vertices for a constant $C_1$ depending only on $\alpha$;

(iii) if moreover $\alpha \le 20^\circ$, there is a constant $C_\alpha$ depending only on $\alpha$ such that the output has at most $C_\alpha N$ triangles whenever some triangulation of $B$ with all angles at least $\alpha$, whose vertices include the input vertices and in which every segment of $X$ and every side of $B$ is a union of edges, has $N$ triangles.

The strict upper bound on $\alpha$ is needed: the analysis requires constants $C_S \ge C_T \ge 1$ with $C_T \ge 1 + 2C_S\sin\alpha$ and $C_S \ge 1 + \sqrt2\,C_T$, which exist exactly when $2\sqrt2\sin\alpha < 1$ (for instance $C_T = (1 + 2\sin\alpha)/(1 - 2\sqrt2\sin\alpha)$ and $C_S = (1+\sqrt2)/(1 - 2\sqrt2\sin\alpha)$). Ruppert defines encroachment by a vertex lying within the diametral circle; the closed-disk convention used here makes an unencroached subsegment the chord of an empty closed disk, hence an edge of every Delaunay triangulation of $V$ whatever cocircular ties occur, and the termination and size arguments go through verbatim with it. The whole square $B$ is meshed; triangles outside a domain of interest may be deleted afterwards. Inputs with segment angles below $90^\circ$ need the source's separate corner-lopping modification and are not covered here.

## Expansion

The local feature size is $1$-Lipschitz. The key lemma is an inductive spacing invariant: input vertices are at distance at least $\mathrm{lfs}$ from all others; a circumcentre $p$ of a skinny triangle (proposed for insertion, whether accepted or rejected) has empty circumcircle of radius $r \ge \mathrm{lfs}(p)/C_T$; a midpoint $p$ of a split subsegment has nearest neighbour at distance at least $\mathrm{lfs}(p)/C_S$. For a skinny triangle with smallest angle $\theta < \alpha$ and shortest edge $ab$ of length $d = 2r\sin\theta$, the induction bounds $\mathrm{lfs}(a) \le C_S d$ and Lipschitz continuity gives $\mathrm{lfs}(p) \le (1 + 2C_S\sin\alpha)\,r$. For a subsegment of half-length $r$ encroached by a vertex on a non-incident segment, $\mathrm{lfs}(p) \le r$ (the $90^\circ$ hypothesis rules out vertices of incident segments in the closed diametral disk); if it is encroached by a rejected circumcentre of radius $r' \le \sqrt2\,r$, then $\mathrm{lfs}(p) \le (1 + \sqrt2\,C_T)\,r$. Vertices inserted later are handled symmetrically, giving the spacing bound with $c_\alpha = 1/(C_S + 1)$.

Spacing proportional to $\mathrm{lfs}$ inside the bounded square $B$ gives termination and, by an area argument with disjoint disks of radius proportional to $\mathrm{lfs}$, the bound $C_1\int_B \mathrm{lfs}^{-2}$ on the number of vertices. At termination no subsegment is encroached, so every subsegment is a Delaunay edge and the triangulation conforms. For (iii), in any triangulation $T$ with all angles at least $\alpha$, neighbouring triangles have comparable edge lengths, which yields $\mathrm{el}_T(q) \le C_4\,\mathrm{lfs}(q)$ for the longest edge $\mathrm{el}_T(q)$ of a triangle containing $q$; then $\int_B \mathrm{lfs}^{-2} \le C_4^2 \sum_{t \in T} \int_t \mathrm{el}_T^{-2} \le C_4^2 (\sqrt3/4)\,N$, and Euler's formula converts vertices to triangles.

Key unstated prerequisites needed before this node is ready for formalization:

- The local feature size of a planar straight-line graph and its Lipschitz property
- The empty-circle property of Delaunay triangles and the Gabriel property of unencroached subsegments
- Packing and area arguments for point sets with spacing proportional to a Lipschitz function
- Grading of edge lengths in triangulations with a lower angle bound

## Depends on

- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)

## Proof depends on

- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)
- [Empty circle characterization of Delaunay edges](../../delaunay-triangulations/empty-circle-characterization-of-delaunay-edges.md)

## Sources

- J. Ruppert, "A Delaunay refinement algorithm for quality 2-dimensional mesh generation", *Journal of Algorithms* 18(3) (1995), 548–585, [https://doi.org/10.1006/jagm.1995.1021](https://doi.org/10.1006/jagm.1995.1021) (Section 2, the algorithm DelaunayRefine; Section 3, Lemma 2 and Theorems 1–2; Section 4, Theorem 3 (section and theorem numbers as in the author's preprint)).
