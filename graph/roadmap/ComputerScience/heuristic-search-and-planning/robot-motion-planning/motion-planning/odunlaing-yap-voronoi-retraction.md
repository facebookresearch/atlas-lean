# Ó'Dúnlaing–Yap retraction method for a moving disc

A disc can move between two placements inside a bounded polygonal workspace exactly when their retractions onto the Voronoi diagram of the walls lie in one connected component of the part of the diagram with enough clearance for the disc.

**Theorem (Ó'Dúnlaing and Yap, 1985).** Running times are in the real RAM model (exact arithmetic on real numbers at unit cost, including square roots and comparisons). Let $\Omega \subset \mathbb{R}^2$ be a bounded open set whose boundary is the union of $n$ segments (a polygonal workspace, possibly with polygonal holes, whose outer boundary acts as an enclosure); let $O = \mathbb{R}^2 \setminus \Omega$ be the closed obstacle set and $c(x) = \operatorname{dist}(x, O)$ the clearance. Let $V \subset \Omega$ be the closure, relative to $\Omega$, of the set of points of $\Omega$ having at least two nearest points in $O$ (the Voronoi diagram of the boundary edges and vertices). For $x \in \Omega \setminus V$ let $p(x)$ be its unique nearest point in $O$ and let $\mathrm{ret}(x)$ be the first point of $V$ on the ray that starts at $x$ and points away from $p(x)$ (this point exists because $\Omega$ is bounded); for $x \in V$ put $\mathrm{ret}(x) = x$. Then $\mathrm{ret} : \Omega \to V$ is a continuous retraction, and the clearance is nondecreasing along the segment from $x$ to $\mathrm{ret}(x)$. Consequently, for every $\rho > 0$, with $F_\rho = \{x \in \Omega : c(x) \ge \rho\}$ the set of admissible centres of a closed disc of radius $\rho$ (touching the walls is allowed), two points $x, y \in F_\rho$ lie in the same connected component of $F_\rho$ if and only if $\mathrm{ret}(x)$ and $\mathrm{ret}(y)$ lie in the same connected component of $V \cap F_\rho$. Deciding this, and outputting a path in $F_\rho$ when one exists, takes $O(n \log n)$ time.

The enclosure matters: for a single square obstacle in the plane with no enclosure, the ray moving away from the midpoint of its top edge never meets the Voronoi diagram, and with no obstacles at all the diagram is empty. The same equivalence holds for the open version $c(x) > \rho$ of the free space by the same argument.

## Expansion

Existence of $\mathrm{ret}(x)$: along the ray $x_t = p(x) + t u$, $t \ge |x - p(x)|$, the point $p(x)$ stays a nearest point and $c(x_t) = t$ for $t$ in an interval $[|x - p(x)|, t^*]$, with $t^*$ finite because $\Omega$ is bounded; since $O$ is polygonal, a point whose unique nearest point lies on a single boundary feature keeps that nearest point slightly further along the ray, so $x_{t^*}$ has at least two nearest points and lies in $V$. Hence the first point of $V$ on the ray exists and the clearance increases along $[x, \mathrm{ret}(x)]$. Continuity of $\mathrm{ret}$ is the main lemma of the source and uses the structure of the Voronoi diagram of segments.

Equivalence: if $\mathrm{ret}(x)$ and $\mathrm{ret}(y)$ are joined by a path in $V \cap F_\rho$, then $x \to \mathrm{ret}(x) \to \mathrm{ret}(y) \to y$ is a path in $F_\rho$, since clearance along the two retraction segments is at least $c(x) \ge \rho$ and $c(y) \ge \rho$. Conversely, if $\gamma$ is a path in $F_\rho$ from $x$ to $y$, then $\mathrm{ret} \circ \gamma$ is a path in $V$ with $c(\mathrm{ret}(\gamma(t))) \ge c(\gamma(t)) \ge \rho$. Algorithm: $V$ is a planar graph with $O(n)$ vertices and arcs (segments and parabolic arcs) computable in $O(n \log n)$ time. Along each arc the clearance is quasiconvex (it decreases and then increases), so the part of an arc with clearance at least $\rho$ consists of at most two closed subarcs; clipping every arc this way, rather than keeping or discarding whole arcs, yields $V \cap F_\rho$ as a graph of size $O(n)$ whose components are found by graph search. Finally $\mathrm{ret}(x)$ and $\mathrm{ret}(y)$ are computed and located in $O(n)$ time.

Key unstated prerequisites needed before this node is ready for formalization:

- Voronoi diagrams of line segments and points: planar graph structure, $O(n)$ size and $O(n \log n)$ construction
- Nearest-point maps to polygonal sets and monotonicity of clearance along retraction rays
- Continuity of the retraction onto the Voronoi diagram and the transfer of path connectivity
- Quasiconvexity of clearance along Voronoi arcs, so that clipping an arc at clearance $\rho$ leaves at most two subarcs

## Depends on

- [Voronoi diagram of a planar point set](../../../computational-geometry/voronoi-diagrams/voronoi-diagram.md)
- [C-obstacle of a translating robot](../c-obstacle-of-a-translating-robot-as-a-minkowski/c-obs-translate.md)

## Proof depends on

- [Voronoi diagram of a planar point set](../../../computational-geometry/voronoi-diagrams/voronoi-diagram.md)
- [C-obstacle of a translating robot](../c-obstacle-of-a-translating-robot-as-a-minkowski/c-obs-translate.md)

## Sources

- C. Ó'Dúnlaing and C. K. Yap, "A “retraction” method for planning the motion of a disc", *Journal of Algorithms* 6(1) (1985), 104–111, [https://doi.org/10.1016/0196-6774(85)90021-5](https://doi.org/10.1016/0196-6774%2885%2990021-5) (main theorem on the retraction onto the Voronoi diagram and the resulting algorithm).
