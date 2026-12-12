# The union of cubes of arbitrary sizes and orientations has at most nearly quadratic complexity

Consider a finite family of cubes in $\mathbb{R}^3$, of arbitrary orientations and arbitrary side lengths. Their facets decompose $\mathbb{R}^3$ into an arrangement, whose vertices, edges, faces and three-dimensional cells are the maximal connected sets contained in the intersection of a fixed subfamily of the facets and meeting no other facet. The *combinatorial complexity* of the union of the cubes is the number of vertices, edges and faces of this arrangement on the boundary of the union.

**Theorem (Ezra and Sharir).** For every $\varepsilon>0$, the combinatorial complexity of the union of $n$ arbitrarily oriented cubes in $\mathbb{R}^3$, of arbitrary side lengths, is $O(n^{2+\varepsilon})$, where the constant of proportionality depends on $\varepsilon$.

## Depends on

None.

## Proof depends on

- [The union of fat tetrahedra has at most nearly quadratic complexity](union-of-fat-tetrahedra.md)

## Expansion

The source derives the theorem from [the bound for fat tetrahedra](union-of-fat-tetrahedra.md): “Since a cube in 3-space can be partitioned into a constant number of $\alpha$-fat tetrahedra, for some appropriate constant parameter $\alpha > 0$, we obtain the following extension of the bound in [24]”, its reference [24] being Pach, Safruti and Sharir.

This page becomes ready once:

- a page states that there are constants $k$ and $\alpha>0$ such that every cube in $\mathbb{R}^3$ is the union of at most $k$ tetrahedra with pairwise disjoint interiors, each with all four solid angles at least $\alpha$, with a source that settles it (proof prerequisite; not yet stated)

## Remarks

The source's claims beyond the statement above. Abstract: the bound for cubes is “again, significantly extending the result of Pach et al. [2003]”. That result, Theorem 1.4 of Pach, Safruti and Sharir, is the bound for cubes whose edge lengths differ by at most a constant factor $\lambda>1$; [the page on fat dihedral wedges](union-of-fat-dihedral-wedges.md) quotes it.

## Sources

- E. Ezra and M. Sharir, “On the union of fat tetrahedra in three dimensions”, *Journal of the ACM* 57(1) (2009), article 2, doi:[10.1145/1613676.1613678](https://doi.org/10.1145/1613676.1613678): Abstract; read in the [authors' preprint](https://web.archive.org/web/20200709051729/https://www.cs.tau.ac.il/research/esther.ezra/PHD_research/Cubes/Journal/Tetrahedra.pdf), whose numbering this page uses: Section 1 (the arrangement and the complexity of the union, p. 1) and Corollary 2.6 with the sentence before it (p. 15).
- J. Pach, I. Safruti and M. Sharir, “The union of congruent cubes in three dimensions”, *Discrete & Computational Geometry* 30 (2003), 133–160, doi:[10.1007/s00454-003-2928-3](https://doi.org/10.1007/s00454-003-2928-3): Theorem 1.4, p. 135.
