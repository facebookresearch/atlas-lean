# A convex Delaunay triangulation with dilation above half pi

**Historical question (TOPP 71).** For a finite planar point set in convex position, is its Delaunay triangulation necessarily a $(\pi/2)$-spanner?

**Counterexample (Bose et al., Theorem 2).** There exist a finite set $P\subset\mathbb{R}^2$ in convex position (every site is a vertex of its convex hull), a Delaunay triangulation $T$ of $P$, and distinct sites $p,q\in P$ such that

$$
\frac{\delta_T(p,q)}{\|p-q\|}\ge 1.5810 > \frac{\pi}{2},
$$

where $\delta_T(p,q)$ is the shortest path length in the straight-edge graph of $T$, with each edge weighted by its Euclidean length. The circumcircle of each triangle of $T$ has no site in its **interior**; other sites may lie on the circle. The witness uses one Delaunay triangulation, not every choice at cocircular sites.

This refutes the proposed bound; it neither rules out a larger uniform bound nor identifies the best one. See [The Delaunay triangulation is a geometric spanner](../../../../ComputerScience/computational-geometry/delaunay-triangulations/the-delaunay-triangulation-is-a-geometric-spanner.md) for the distinct upper-bound problem.

## Depends on

- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Delaunay triangulation](../../../../ComputerScience/computational-geometry/delaunay-triangulations/delaunay-triangulation.md)
- [Geometric spanner](../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md)

## Proof depends on

- [Arc versus chord detour in a unit circular sector](arc-versus-chord-detour-in-a-unit-circular-sector.md)

## Proof outline

Sample two outward-facing unit semicircles whose centers are a horizontal distance $d$ apart. The triangulation in Figure 3 uses chords within each semicircle and triangulates the rectangle between their diameters. The sector comparison controls potential shortcuts through the chords. For the pair marked in Figure 3, at angle $\alpha$ from the horizontal, the boundary route and the route using a diameter have limiting lengths $\pi+d$ and $\pi+2-2\alpha+d$, respectively. These are limits of lengths of polygonal routes, not lengths assigned to curved graph edges.

At $\alpha=1$ the two limits agree. The direct distance is $\sqrt{4+d^2+4d\cos 1}$; for $d=0.29$ the paper's limiting ratio is strictly above $\pi/2$. Theorem 2 and the paragraph immediately following it give the finite witness and its bound. The separate construction later in §2 is not the convex-position witness.

## Sources

- [The Open Problems Project, problem 71](https://topp.openproblem.net/p71), historical question.
- P. Bose, L. Devroye, M. Löffler, J. Snoeyink and V. Verma, [Almost all Delaunay triangulations have stretch factor greater than $\pi/2$](https://luc.devroye.org/Bose+Devroye+Loeffler+Snoeyink+Verma-DelaunayStretchFactor-2011.pdf), *Computational Geometry* 44 (2011), 121–127, DOI [10.1016/j.comgeo.2010.09.009](https://doi.org/10.1016/j.comgeo.2010.09.009): §1 for the empty-interior convention; §2, pp. 122–123, Figure 3, Theorem 2 and the following paragraph for the convex construction and the finite bound.
