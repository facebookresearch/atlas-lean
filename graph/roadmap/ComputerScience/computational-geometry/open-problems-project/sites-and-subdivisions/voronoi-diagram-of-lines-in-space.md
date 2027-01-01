# Euclidean Voronoi diagram of lines in space

Let the *sites* be a finite set $L$ of $n \ge 1$ lines in $\mathbb{R}^3$. The distance from a point $x$ to a site $\ell$ is the Euclidean distance to the whole line, $d(x, \ell) = \min\{\lVert x - y \rVert : y \in \ell\}$.

The *nearest sites* of a point $x$ are the lines $\ell$ with $d(x, \ell) = \min_{\ell' \in L} d(x, \ell')$. The *Voronoi diagram* of $L$ is the partition of $\mathbb{R}^3$ into maximal connected cells, of various dimensions, on each of which the set of nearest sites is the same: the minimization diagram of the functions $x \mapsto d(x, \ell)$, $\ell \in L$, whose faces are the maximal connected regions over which the minimum is attained by the same set of functions. Its *combinatorial complexity* is the number of its cells of all dimensions.

Distance to a closed segment is a different model, with [its own page](voronoi-diagram-of-segments-in-space.md).

## Related topics

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md): the diagram of point sites in the plane.

## Remarks

Papadopoulou and Wang (SoCG 2026, Section 2) treat lines in general position: the lines are pairwise skew, no three are parallel to a common plane, no sphere is tangent to five of them or to four of them at coplanar points, and no four have directions that are cocircular on the sphere of directions. For such lines the regions of points closer to one line than to every other line are the three-dimensional cells of the nearest diagram. For $n \ge 2$ they do not cover space: the points with several nearest lines form its two-dimensional faces, edges and vertices, and all these cells together partition space as a cell complex.

## Sources

- E. Papadopoulou and Z. Wang, "The Voronoi Diagram of Four Lines in $\mathbb{R}^3$", *42nd International Symposium on Computational Geometry* (SoCG 2026), LIPIcs 367, Article 84, doi:[10.4230/LIPIcs.SoCG.2026.84](https://doi.org/10.4230/LIPIcs.SoCG.2026.84), Section 2: the distance from a point to a line as the least distance to a point of the line, and, for lines in general position, the assumptions and the cell complex described in the Remarks.
- P. K. Agarwal and M. Sharir, "Arrangements and their applications", in J.-R. Sack and J. Urrutia (eds.), *Handbook of Computational Geometry*, Elsevier, 2000, pp. 49–119, doi:[10.1016/B978-044482537-7/50003-6](https://doi.org/10.1016/B978-044482537-7/50003-6); numbering of the authors' copy dated April 14, 1998, <https://www.cs.tau.ac.il/~michas/arrsurv.pdf>: Section 3 (the lower envelope $L_\Gamma(\mathbf{x}) = \min_i \gamma_i(\mathbf{x})$ of a collection $\Gamma$ of functions, and its minimization diagram $\mathcal{M}(\Gamma)$, whose faces are the maximal connected regions where the same functions attain the minimum and whose combinatorial complexity is the number of its faces of all dimensions, pp. 9–10).
- E. Park and K. Han, "Quadratic Complexity of Voronoi Diagrams in $\mathbb{R}^3$ for Lines from One Ruling of a Regulus", arXiv:2608.27114v3, 2026, <https://arxiv.org/abs/2608.27114v3>, Section 1 (the same measure, counting vertices, edges, two-dimensional faces and connected three-dimensional cells). The source is an unrefereed preprint.
