# Euclidean Voronoi diagram of segments in space

Let the *sites* be a finite set $S$ of $n$ closed line segments in $\mathbb{R}^3$. The distance from a point $x$ to a site $s$ is the Euclidean distance to the closed segment, $d(x, s) = \min\{\lVert x - y \rVert : y \in s\}$, which differs from the distance to the line through $s$.

The *nearest sites* of a point $x$ are the sites $s$ with $d(x, s) = \min_{s' \in S} d(x, s')$. The *Voronoi diagram* of $S$ is the partition of $\mathbb{R}^3$ into maximal connected cells, of various dimensions, on each of which the set of nearest sites is the same: the minimization diagram of the functions $x \mapsto d(x, s)$, $s \in S$, whose faces are the maximal connected regions over which the minimum is attained by the same set of functions. Its *combinatorial complexity* is the number of its cells of all dimensions.

Distance to a whole line is a different model, with [its own page](voronoi-diagram-of-lines-in-space.md).

## Related topics

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md): the diagram of point sites in the plane.

## Sources

- P. K. Agarwal and M. Sharir, "Arrangements and their applications", in J.-R. Sack and J. Urrutia (eds.), *Handbook of Computational Geometry*, Elsevier, 2000, pp. 49–119, doi:[10.1016/B978-044482537-7/50003-6](https://doi.org/10.1016/B978-044482537-7/50003-6); numbering of the authors' copy dated April 14, 1998, <https://www.cs.tau.ac.il/~michas/arrsurv.pdf>: Section 3 (the lower envelope $L_\Gamma(\mathbf{x}) = \min_i \gamma_i(\mathbf{x})$ of a collection $\Gamma$ of functions, and its minimization diagram $\mathcal{M}(\Gamma)$: "A face of $\mathcal{M}(\Gamma)$ is a maximal connected region over which $L(\Gamma)$ is attained by the same set of functions …", whose number of faces of all dimensions is the combinatorial complexity, pp. 9–10) and Section 8 (p. 30: the Voronoi diagram $\mathrm{Vor}_\rho(S)$ "is a partition of $\mathbb{R}^d$ into maximal connected cells of various dimensions, where each cell $C$ has the following property. There is a subset $S_C \subseteq S$ so that for any $\mathbf{x} \in C$ $S_C = \{s \in S : \rho(\mathbf{x}, s) = \min_{s' \in S} \rho(\mathbf{x}, s')\}$", and "Edelsbrunner and Seidel [148] observed that $\mathrm{Vor}_\rho(S)$ is the minimization diagram of $\Gamma$"). Section 8 states this for pairwise disjoint convex sites; for sites that meet, the page uses the minimization diagram of Section 3 directly.
- G. Barequet, E. Papadopoulou and M. Suderland, "Unbounded Regions of High-Order Voronoi Diagrams of Lines and Segments in Higher Dimensions", *30th International Symposium on Algorithms and Computation* (ISAAC 2019), LIPIcs 149, Article 62, doi:[10.4230/LIPIcs.ISAAC.2019.62](https://doi.org/10.4230/LIPIcs.ISAAC.2019.62), Section 2.1 (sites that are "n (possibly intersecting) line segments or n lines in Rᵈ", and the distance from a point to a site as the minimum Euclidean distance to the points of the site).
- [The Open Problems Project, problem 3](https://topp.openproblem.net/p3), source file `Problems/P.000003` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (the Voronoi diagram of a set of line segments in three dimensions).
