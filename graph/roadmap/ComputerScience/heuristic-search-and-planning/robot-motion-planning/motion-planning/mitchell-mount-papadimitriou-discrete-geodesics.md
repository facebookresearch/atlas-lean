# Mitchell–Mount–Papadimitriou discrete geodesic algorithm

Shortest paths along a closed polyhedral surface, convex or not, from a fixed source to all points can be encoded in n squared log n time and n squared space by a continuous Dijkstra propagation of intervals.

**Theorem (Mitchell, Mount and Papadimitriou, 1987).** Running times are in the real RAM model (exact arithmetic on real numbers at unit cost, including square roots and comparisons). Let $\mathcal{S} \subset \mathbb{R}^3$ be a polyhedral surface without boundary: a finite set of nondegenerate triangles meeting edge to edge, such that every edge lies in exactly two triangles and the triangles around each vertex form a single cycle, so that $\mathcal{S}$ is a compact connected 2-manifold, convex or not; let $n$ be its number of edges. Distances are intrinsic: $d_{\mathcal{S}}(p, q)$ is the infimum of Euclidean lengths of paths in $\mathcal{S}$ from $p$ to $q$, and it is attained. Every shortest path is straight inside each face, unfolds to a straight segment along every maximal run of faces it crosses between vertices of $\mathcal{S}$, and passes through a vertex $v$ in its relative interior only if the total face angle at $v$ is at least $2\pi$. Given $s \in \mathcal{S}$, one can compute in $O(n^2 \log n)$ time and $O(n^2)$ space a subdivision of the faces of $\mathcal{S}$ with a point-location structure such that, for every query point $q$ given with a face containing it, $d_{\mathcal{S}}(s, q)$ is reported in $O(\log n)$ time and a shortest path from $s$ to $q$ in $O(\log n + m)$ time, where $m$ is the number of faces the path crosses.

The source also handles several sources (computing the geodesic Voronoi diagram). On surfaces with boundary, shortest paths may in addition bend at boundary vertices whose interior angle exceeds $\pi$, even when the total angle there is less than $2\pi$ (for example at the reflex corner of an L-shaped flat polygon); that variant is not stated here.

## Expansion

Structure: a path through a vertex of total angle less than $2\pi$ can be shortened on the side where the angle is less than $\pi$, and inside faces or across edges a shortest path is locally straight in the unfolding. The algorithm propagates *intervals of optimality* along edges. An interval $I$ on an edge $e$ stores a pseudo-source $u$ (the source $s$ or a vertex of total angle at least $2\pi$), the position $\hat u$ of $u$ in the plane of the face sequence unfolded from $u$ to $e$, and the accumulated weight $\sigma = d_{\mathcal{S}}(s, u)$; for $p \in I$ the candidate distance is $\sigma + |p - \hat u|$. Candidate intervals are processed in increasing order of their minimum distance with a priority queue (continuous Dijkstra), propagated across the next face, and trimmed against intervals already present on the target edge; a vertex of total angle at least $2\pi$ reached by the wavefront becomes a new pseudo-source with its exact distance as weight.

The key lemma is that every edge is subdivided into $O(n)$ final intervals, giving $O(n^2)$ intervals, $O(n^2)$ space and $O(n^2 \log n)$ time with the priority queue. Inside each face the intervals on its three edges determine a subdivision into regions with a common pseudo-source, bounded by straight segments and hyperbolic arcs (bisectors of additively weighted points); planar point location in this subdivision answers queries, and the path is recovered by unfolding back through the stored face sequence.

Key unstated prerequisites needed before this node is ready for formalization:

- Polyhedral 2-manifolds, intrinsic distance, and unfolding of face sequences
- Local structure of geodesics: straightness in the unfolding and bending only at vertices of total angle at least $2\pi$
- Intervals of optimality with pseudo-sources and additive weights, and the $O(n)$ bound on intervals per edge
- Priority-queue continuous Dijkstra and planar point location in subdivisions bounded by additively weighted bisectors

## Depends on

- [Running time of dense Dijkstra](../../../graph-algorithms/shortest-paths/dijkstra-s-algorithm/dijkstra-time.md)

## Proof depends on

- [Running time of dense Dijkstra](../../../graph-algorithms/shortest-paths/dijkstra-s-algorithm/dijkstra-time.md)

## Sources

- J. S. B. Mitchell, D. M. Mount and C. H. Papadimitriou, "The discrete geodesic problem", *SIAM Journal on Computing* 16(4) (1987), 647–668, [https://doi.org/10.1137/0216045](https://doi.org/10.1137/0216045) (main theorem, stated in the abstract).
