# Rippa's theorem that the Delaunay triangulation minimizes roughness

For any data values at the points of a planar point set, every Delaunay triangulation gives the piecewise-linear interpolant of minimum Dirichlet energy among all triangulations of the points; flips in cocircular quadrilaterals leave the energy unchanged.

**Theorem (Rippa, 1990).** Let $P \subset \mathbb{R}^2$ be a set of $n \ge 3$ points, not all on one line, with convex hull $\Omega$, and let $z : P \to \mathbb{R}$ be arbitrary. For a triangulation $T$ of $P$ (a triangulation of $\Omega$ with vertex set $P$) let $f_T : \Omega \to \mathbb{R}$ be the continuous function that is affine on each triangle of $T$ and equals $z$ on $P$, and let its *roughness* be $R(T) = \int_\Omega |\nabla f_T|^2\,dx$, computed triangle by triangle. Then every Delaunay triangulation $T_D$ of $P$ satisfies $R(T_D) \le R(T)$ for every triangulation $T$ of $P$; in particular all Delaunay triangulations of $P$ have the same roughness. Here $R(T)$ is given by the cotangent formula

$$
R(T) = \frac{1}{2} \sum_{\{p,q\} \in E_{\mathrm{int}}(T)} \bigl(\cot\alpha_{pq} + \cot\beta_{pq}\bigr)\,(z_p - z_q)^2 + \frac{1}{2} \sum_{\{p,q\} \in E_{\partial}(T)} \cot\alpha_{pq}\,(z_p - z_q)^2,
$$

where $E_{\mathrm{int}}(T)$ is the set of edges shared by two triangles, $\alpha_{pq}$ and $\beta_{pq}$ being the two angles opposite $pq$, and $E_\partial(T)$ is the set of edges on $\partial\Omega$, which have a single opposite angle $\alpha_{pq}$.

## Expansion

The cotangent formula follows by summing over the triangles the identity $\int_t |\nabla f|^2 = \frac12 \sum \cot\theta_k\,(z_i - z_j)^2$ for an affine $f$ on a triangle $t$, the sum running over the three edges $ij$ of $t$ with opposite angles $\theta_k$. Flip lemma: let $abcd$ be a convex quadrilateral (counterclockwise) and let $T_{ac}$, $T_{bd}$ be triangulations that agree outside it and use the diagonal $ac$, respectively $bd$, inside. The difference $D = R(T_{ac}) - R(T_{bd})$ is a quadratic form in $(z_a, z_b, z_c, z_d)$ that vanishes when the four values are restrictions of an affine function and is unchanged by adding one (the cross term $\int \nabla f \cdot \nabla \ell$ for affine $\ell$ depends only on boundary values, which agree). Hence $D = \kappa\,\delta^2$, where $\delta = z_d - \ell_{abc}(d)$ and $\ell_{abc}$ is the affine interpolant of the data at $a, b, c$, and $\kappa$ depends only on the four points; evaluating the cotangent formula shows that $\kappa$ has the sign of the in-circle predicate: $\kappa > 0$ if $d$ lies inside the circumcircle of $abc$ (so $ac$ is illegal), $\kappa < 0$ if outside, and $\kappa = 0$ if the four points are cocircular.

Now start from any triangulation $T$ and flip strictly illegal edges; each flip increases the sorted angle sequence, so the process terminates, it does not increase $R$ by the flip lemma, and it ends in a triangulation all of whose edges are locally Delaunay, hence Delaunay. So some Delaunay triangulation $T'$ has $R(T') \le R(T)$. Finally, two Delaunay triangulations differ only in how they triangulate the faces of the Delaunay subdivision, which are convex polygons inscribed in circles; triangulations of a convex polygon are connected by diagonal flips, each inside a cocircular quadrilateral, where $\kappa = 0$. Hence all Delaunay triangulations have the same roughness, and $R(T_D) = R(T') \le R(T)$.

Key unstated prerequisites needed before this node is ready for formalization:

- The cotangent formula for the Dirichlet energy of a piecewise-affine function on a triangulation, with one-sided boundary terms
- The in-circle criterion for illegal edges and Lawson flipping of strictly illegal edges, valid also with cocircular points
- The local characterization of Delaunay triangulations (locally Delaunay everywhere implies Delaunay)
- Connectivity of the flip graph of triangulations of a convex polygon

## Depends on

- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)

## Proof depends on

- [Delaunay triangulation](../../delaunay-triangulations/delaunay-triangulation.md)
- [Lawson's flip algorithm](../../delaunay-triangulations/lawson-s-flip-algorithm.md)
- [The in-circle criterion for illegal edges](../../delaunay-triangulations/the-in-circle-criterion-for-illegal-edges.md)
- [Delaunay's theorem on locally Delaunay triangulations](../../delaunay-triangulations/delaunay-s-theorem-on-locally-delaunay-triangulations.md)

## Sources

- S. Rippa, "Minimal roughness property of the Delaunay triangulation", *Computer Aided Geometric Design* 7(6) (1990), 489–497, [https://doi.org/10.1016/0167-8396(90)90011-f](https://doi.org/10.1016/0167-8396%2890%2990011-f) (main theorem, stated in the abstract and introduction).
