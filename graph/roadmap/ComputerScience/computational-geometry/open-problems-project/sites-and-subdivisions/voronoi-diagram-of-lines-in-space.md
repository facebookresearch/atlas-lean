# Euclidean Voronoi diagram of lines in space

Let the *sites* be a finite set $L$ of $n$ lines in $\mathbb{R}^3$. The distance from a point $x$ to a site $\ell$ is the Euclidean distance to the whole line, $d(x, \ell) = \min\{\lVert x - y \rVert : y \in \ell\}$.

The *nearest sites* of a point $x$ are the lines $\ell$ with $d(x, \ell) = \min_{\ell' \in L} d(x, \ell')$. The *Voronoi diagram* of $L$ is the partition of $\mathbb{R}^3$ into maximal connected cells, of various dimensions, on each of which the set of nearest sites is the same: the minimization diagram of the functions $x \mapsto d(x, \ell)$, $\ell \in L$, whose faces are the maximal connected regions over which the minimum is attained by the same set of functions. Its *combinatorial complexity* is the number of its cells of all dimensions.

Distance to a closed segment is a different model, with [its own page](voronoi-diagram-of-segments-in-space.md).

## Related topics

- [Voronoi diagram of a planar point set](../../voronoi-diagrams/voronoi-diagram.md): the diagram of point sites in the plane.

## Remarks

The source's claims beyond the statement above. For lines in general position, which Papadopoulou and Wang define as "(1) lines are pairwise skew, and no three lines are parallel to a common plane; (2) no sphere can be tangent to four lines with coplanar tangency points; (3) no sphere is tangent to five lines; (4) no four lines have direction vectors whose representations on the sphere of directions are cocircular", they write: "The nearest Voronoi diagram of L, denoted NVD(L), subdivides $\mathbb{R}^3$ into maximal regions, each consisting of points closer to one line than to any other line" and "Each diagram is a 3D cell complex, whose features are vertices, edges, faces (2D), and cells (3D)." (SoCG 2026, Section 2).

## Sources

- E. Papadopoulou and Z. Wang, "The Voronoi Diagram of Four Lines in $\mathbb{R}^3$", *42nd International Symposium on Computational Geometry* (SoCG 2026), LIPIcs 367, Article 84, doi:[10.4230/LIPIcs.SoCG.2026.84](https://doi.org/10.4230/LIPIcs.SoCG.2026.84), Section 2: "The distance d(x, ℓ) from a point x ∈ R³ to a line ℓ ∈ L is defined as d(x, ℓ) = min{d(x, y) | y ∈ ℓ}", and, for lines in general position, the passages quoted in the Remarks.
- P. K. Agarwal and M. Sharir, "Arrangements and their applications", in J.-R. Sack and J. Urrutia (eds.), *Handbook of Computational Geometry*, Elsevier, 2000, pp. 49–119, doi:[10.1016/B978-044482537-7/50003-6](https://doi.org/10.1016/B978-044482537-7/50003-6); numbering of the authors' copy dated April 14, 1998, <https://www.cs.tau.ac.il/~michas/arrsurv.pdf>: Section 3 (the lower envelope $L_\Gamma(\mathbf{x}) = \min_i \gamma_i(\mathbf{x})$ of a collection $\Gamma$ of functions, and its minimization diagram $\mathcal{M}(\Gamma)$: "A face of $\mathcal{M}(\Gamma)$ is a maximal connected region over which $L(\Gamma)$ is attained by the same set of functions …", whose number of faces of all dimensions is the combinatorial complexity, pp. 9–10).
- E. Park and K. Han, "Quadratic Complexity of Voronoi Diagrams in $\mathbb{R}^3$ for Lines from One Ruling of a Regulus", arXiv:2608.27114v3, 2026, <https://arxiv.org/abs/2608.27114v3>, Section 1 (the same measure, "the total number of vertices, edges, two-dimensional faces, and connected three-dimensional cells"). The source is an unrefereed preprint.
