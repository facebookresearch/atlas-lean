# Halperin–Sharir near-quadratic free space of a moving polygon

For an arbitrary polygon with k sides translating and rotating in a polygonal region bounded by n edges, the connected component of the free configuration space containing a given free placement can be computed in randomized expected time O((kn)^{2+ε}), which yields near-quadratic motion planning.

**Theorem (Halperin and Sharir, 1996).** Running times are in the real RAM model (exact real arithmetic at unit cost, including comparisons of real roots of polynomials of constant degree). Let $B$ be a polygon with $k$ sides, not necessarily convex, and let $V \subset \mathbb{R}^2$ be an open polygonal region bounded by $n$ edges; assume, as in the source, that the boundaries of $B$ and of $V$ lie in the closures of their interiors. A placement $Z = (x, y, \theta) \in \mathbb{R}^2 \times S^1$ gives the position of a fixed reference point of $B$ and the orientation of $B$. $Z$ is *free* if $B$ at $Z$ is disjoint from the complement $V^c$; the free configuration space $FP$ is open, and its boundary consists of *semifree* placements, at which $B$ touches $V^c$ while its interior stays disjoint from $V^c$. The *contact surfaces* are the closed surface patches $\Sigma$ of placements at which a given corner of $B$ lies on a given closed edge of $V$, or a given closed side of $B$ passes through a given vertex of $V$. There are $N = O(kn)$ of them. In the coordinates $(x, y, \tan(\theta/2))$ each is a two-dimensional algebraic patch of constant maximum degree whose relative boundary consists of $O(1)$ algebraic arcs, among them the curves of placements at which a corner of $B$ coincides with a vertex of $V$. Assume that $B$ and $V$ are in general position in the sense of Leven and Sharir. Then:

1. For every free placement $Z$, the connected component $C$ of $FP$ containing $Z$ is the connected component of $(\mathbb{R}^2 \times S^1) \setminus \bigcup \Sigma$ containing $Z$, so its boundary is contained in the union of the closed patches, corner–vertex curves included.
2. (Cited from the source, §1.) The combinatorial complexity of $C$, the number of vertices, edges and two-dimensional faces of the arrangement of $\Sigma$ that appear on the boundary of $C$, is $O(N^{2+\varepsilon}) = O((kn)^{2+\varepsilon})$ for every $\varepsilon > 0$.
3. A representation of $C$, decomposed into subcells of constant description complexity, can be computed by a randomized algorithm in expected time $O((kn)^{2+\varepsilon})$ for every $\varepsilon > 0$; the algorithm can be made deterministic with the same asymptotic running time.
4. The structure built in part 3, of size $O((kn)^{2+\varepsilon})$, decides in $O(\log kn)$ time whether a query placement is free and reachable from $Z$ by a collision-free motion, and supports computing such a motion between $Z$ and a query placement in $O((kn)^{2+\varepsilon})$ time.

The constants of proportionality depend on $\varepsilon$.

## Expansion

Part 1 is the observation in the source's introduction: a motion from a free placement stays free until it first meets a contact surface, and becomes nonfree once it crosses one. The boundary of $C$ is contained in the union of the *closed* patches, including their boundary arcs (most placements on these patches need not lie on this particular component, so containment, not equality, is claimed). If $B$ and $V^c$ meet only at a corner of $B$ coinciding with a vertex of $V$, with the two local wedges on opposite sides, the placement is on the boundary of $FP$, yet it lies on no open corner–edge or side–vertex patch, only on a corner–vertex boundary arc shared by up to four closed patches.

Part 2 is cited from the motion-planning paper (§1), which obtains it from the authors' near-quadratic bound for a single cell in an arrangement of surface patches in three dimensions; the reduction is not reproduced here. In particular, part 2 is not derived on this page by checking the single-cell theorem's hypotheses for the closed patches: a corner–vertex curve lies on the two closed patches of that corner against the two edges at that vertex and on the two closed patches of the two sides at that corner against that vertex, so these closed patches have infinitely many common points and a hypothesis of boundedly many triple intersections fails for them; a direct derivation would need the source's own incidence convention or a perturbation together with an argument charging every boundary feature of $C$. The motion-planning paper represents orientations by the coordinate $\tan(\theta/2)$ and treats the cross-section plane at the starting orientation as an additional surface (§2, in the discussion of $\theta$-minima of subcells); Agarwal, Aronov and Sharir likewise use one chart and identify the cross-sections at $\theta = \pm\pi$.

For part 3, the algorithm takes a random sample of $r = O(1)$ patches, computes the cell containing $Z$ in the sample's arrangement, and decomposes it into $O(r^{2+\varepsilon})$ subcells of constant description complexity. The decomposition has two stages. First, vertical extensions are added from the endpoints of the $\theta$-cross-section segments, giving subcells whose cross-sections are convex and vary continuously. Then balanced triangulations of these cross-sections are maintained as $\theta$ sweeps, each event creating only $O(\log^2 r)$ triangles. The algorithm recurses on the patches crossing each subcell and glues the recursive cells. The recurrence $T(N) \le c\, r^{2+\varepsilon} T(c_1 (N/r) \log r) + O(N^{2+\varepsilon})$ gives part 3. Keeping the recursive structure gives the point-location and motion-planning data structure of part 4.

Key unstated prerequisites needed before this node is ready for formalization:

- The configuration space $\mathbb{R}^2 \times S^1$ of a rigid polygon, free and semifree placements, and the closed contact patches with their corner–vertex boundary arcs.
- Leven–Sharir general position, and the proof that crossing a contact patch makes a free placement nonfree.
- The near-quadratic single-cell bound for arrangements of surface patches in three dimensions, and its application in the source to the free component of a polygon moving among polygonal walls (part 2), which this page cites rather than derives.
- The chart $\tan(\theta/2)$ of the orientation circle with the starting cross-section as an additional surface.
- The two-stage subcell decomposition with balanced triangulations, $\varepsilon$-net sampling, and the randomized recursion with gluing.

## Depends on

- [Planar placement of a rigid body](../configuration-spaces-for-motion-planning/planar-placement.md)

## Proof depends on

- [Planar placement of a rigid body](../configuration-spaces-for-motion-planning/planar-placement.md)
- [Halperin–Sharir single-cell bound in three dimensions](../../../computational-geometry/davenport-schinzel-sequences/halperin-sharir-single-cell-in-three-dimensions.md)
- [C-obstacle of a translating robot](../c-obstacle-of-a-translating-robot-as-a-minkowski/c-obs-translate.md)
- [Lower envelopes of functions are Davenport–Schinzel sequences](../../../computational-geometry/davenport-schinzel-sequences/lower-envelopes-of-functions-are-davenport-schinzel-sequences.md)

## Sources

- D. Halperin and M. Sharir, "A near-quadratic algorithm for planning the motion of a polygon in a polygonal environment", *Discrete & Computational Geometry* 16(2) (1996), 121–134, [https://doi.org/10.1007/bf02716803](https://doi.org/10.1007/bf02716803); journal numbering (§1 for the model, contact surfaces, general position, part 1 and the complexity bound of part 2; §2 for the decomposition and Theorem 2.1, which is part 3, with the following Remark on derandomization; the closing paragraph of §2 for part 4). A preliminary version appeared as "Near-quadratic bounds for the motion planning problem for a polygon in a polygonal environment", Proc. 34th IEEE Symposium on Foundations of Computer Science (1993), 382–391.
- D. Halperin and M. Sharir, "Almost tight upper bounds for the single cell and zone problems in three dimensions", *Discrete & Computational Geometry* 14 (1995), 385–410, [https://doi.org/10.1007/bf02570714](https://doi.org/10.1007/bf02570714) (the near-quadratic single-cell bound in three dimensions, on which the motion-planning paper's §1 bases part 2, and §1 for the polygon motion-planning setting).
- P. K. Agarwal, B. Aronov and M. Sharir, "Motion planning for a convex polygon in a polygonal environment", *Discrete & Computational Geometry* 22 (1999), 201–221, [https://doi.org/10.1007/pl00009455](https://doi.org/10.1007/pl00009455) (§2 for the $\tan(\theta/2)$ chart and the gluing of the cross-sections $\theta = \pm\pi$).
