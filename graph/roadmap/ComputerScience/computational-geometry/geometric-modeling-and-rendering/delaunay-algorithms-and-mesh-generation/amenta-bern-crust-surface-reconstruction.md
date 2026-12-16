# Amenta–Bern surface reconstruction by Voronoi filtering

From a sufficiently dense sample of a smooth closed surface in space, Voronoi filtering with poles keeps Delaunay triangles that lie close to the surface; after filtering by normals and trimming, they have nearly correct normals and form a piecewise-linear surface homeomorphic to the original one.

**Theorem (Amenta and Bern, 1999).** Let $F \subset \mathbb{R}^3$ be a compact embedded $C^2$ surface without boundary (it may have several components). Its *medial axis* $M$ is the closure of the set of points of $\mathbb{R}^3$ having at least two nearest points on $F$, and the *local feature size* of $x \in F$ is $\mathrm{lfs}(x) = \operatorname{dist}(x, M)$, which is positive. For $r > 0$ a finite set $S \subset F$ is an *$r$-sample* of $F$ if $\operatorname{dist}(x, S) \le r\,\mathrm{lfs}(x)$ for every $x \in F$. Assume the general-position conventions under which the source's constructions are cell complexes of the expected dimensions: the Delaunay triangulations of $S$ and of $S \cup P$ below are simplicial, no Voronoi cell of $S$ is unbounded on both sides of $F$, and $F$ meets the faces of the Voronoi diagram of $S$ generically, so that the *restricted Voronoi diagram* (the Voronoi cells of $S$ intersected with $F$) is a cell decomposition of $F$. A triangle with vertices in $S$ is *good* if it is dual to a vertex of the restricted Voronoi diagram.

*Algorithm.* For $s \in S$ with Voronoi cell $V_s$, the first pole $p^+(s)$ is the vertex of $V_s$ farthest from $s$ if $V_s$ is bounded, and otherwise (when $s$ is a vertex of $\operatorname{conv}(S)$) a point at infinity in the direction of the average outward normal of the hull facets at $s$; the second pole $p^-(s)$ is the vertex $p$ of $V_s$ farthest from $s$ among those with $\angle p^+(s)\, s\, p > \pi/2$. Let $P$ be the set of all poles at finite distance. The *crust* is the set of triangles of the Delaunay triangulation of $S \cup P$ whose three vertices lie in $S$. For $\theta > 0$ the *$\theta$-crust* is obtained by deleting every crust triangle $T$ such that, for some vertex $v$ of $T$, the angle in $[0, \pi/2]$ between the normal line of $T$ and the vector from $v$ to $p^+(v)$ exceeds $\theta$ if $v$ is a vertex of largest angle of $T$, and exceeds $3\theta/2$ otherwise. The *trimmed $\theta$-crust* is obtained by orienting triangles and poles consistently (starting at a sample on the convex hull), repeatedly deleting triangles incident to a *sharp* edge (an edge two of whose cyclically consecutive incident triangles form a dihedral angle greater than $3\pi/2$; an edge with one incident triangle counts as sharp), and keeping the outside of the remaining triangles. Then:

(i) if $r \le 0.1$, the good triangles form a polyhedral surface homeomorphic to $F$, and every good triangle belongs to the crust;

(ii) if $r \le 0.06$, every point $t$ of every crust triangle satisfies $\|t - q\| \le 5r\,\mathrm{lfs}(q)$ for some $q \in F$;

(iii) there are absolute constants $r_1 \in (0, 0.06]$ and $C$ such that if $r \le r_1$ and $\theta = 4r$, then for every triangle $T$ of the $\theta$-crust and every $t \in T$ the angle between the normal line of $T$ and the normal line of $F$ at the point of $F$ nearest to $t$ is at most $C\sqrt{r}$;

(iv) there is an absolute constant $r_2 > 0$ such that if $r \le r_2$ and $\theta = 4r$, the trimmed $\theta$-crust is a piecewise-linear surface homeomorphic to $F$.

In (iii) the nearest point is unique: by (ii) there is $q \in F$ with $\|t - q\| \le 5r\,\mathrm{lfs}(q) < \mathrm{lfs}(q)$, so $\operatorname{dist}(t, M) > 0$, and a point off the medial axis has exactly one nearest point on $F$. The explicit thresholds $0.1$ and $0.06$ are those of the source; for the normal and topology guarantees (iii) and (iv) the source asserts only the existence of a sufficiently small threshold, and its normal bound is of order $\sqrt{r}$, not $r$.

## Expansion

The proof starts from two facts about $r$-samples: $\mathrm{lfs}$ is $1$-Lipschitz on $F$, and each Voronoi cell $V_s$ is long and thin in the normal direction (on each side of $F$ it contains a point at distance at least $\mathrm{lfs}(s)$ from $s$, while $V_s \cap F$ lies in a small ball around $s$). It follows that the vector from $s$ to either pole makes an angle $O(r)$ with the normal line of $F$ at $s$. For (i) the source verifies the closed-ball property of the restricted Voronoi diagram (each closed Voronoi face of dimension $k$ meets $F$ in the empty set or a closed topological $(k-1)$-ball) and applies the Edelsbrunner–Shah theorem on triangulating topological spaces, so the dual of the restricted Voronoi diagram, the good triangles, is homeomorphic to $F$; a good triangle is in the crust because its Delaunay ball, centred at a restricted Voronoi vertex, is small compared with $\mathrm{lfs}$ while the poles lie near the medial axis.

For (ii) the source defines inside each polar ball a forbidden region that large crust triangles cannot enter, which confines every crust triangle to the $5r\,\mathrm{lfs}$-neighbourhood of $F$. For (iii) it treats triangles with circumradius at most $\sqrt{r}\,\mathrm{lfs}$ of a vertex separately from larger ones, using the normal filter with threshold $\theta = 4r$ against the pole directions; this case split is what produces the $\sqrt{r}$ rate. For (iv) normal filtering keeps all good triangles, the orientation by poles is consistent by (iii), and the nearest-point map from the trimmed crust to $F$ is injective on each triangle and across triangles, giving the homeomorphism.

Key unstated prerequisites needed before this node is ready for formalization:

- The medial axis of a compact $C^2$ surface, positivity and the $1$-Lipschitz property of the local feature size
- Voronoi diagrams and Delaunay triangulations in $\mathbb{R}^3$ and the restricted Voronoi diagram of a sample on a surface
- The Edelsbrunner–Shah closed-ball theorem: a closed-ball cell decomposition is homeomorphic to its dual nerve
- Normal variation of a surface in terms of local feature size, and the nearest-point projection onto a surface

## Depends on

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md)
- [The Delaunay graph is dual to the Voronoi diagram](../../delaunay-triangulations/the-delaunay-graph-is-dual-to-the-voronoi-diagram.md)

## Proof depends on

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md)
- [The Delaunay graph is dual to the Voronoi diagram](../../delaunay-triangulations/the-delaunay-graph-is-dual-to-the-voronoi-diagram.md)

## Sources

- N. Amenta and M. Bern, "Surface reconstruction by Voronoi filtering", *Discrete & Computational Geometry* 22(4) (1999), 481–504, [https://doi.org/10.1007/pl00009475](https://doi.org/10.1007/pl00009475) (Section 3, the algorithm of Figure 1; Section 4, Theorems 2–6, numbered as in the authors' journal manuscript).
