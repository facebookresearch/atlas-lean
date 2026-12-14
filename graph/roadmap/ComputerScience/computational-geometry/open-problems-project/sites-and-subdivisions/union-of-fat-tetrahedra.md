# The union of fat tetrahedra has at most nearly quadratic complexity

For $\beta>0$, a tetrahedron in $\mathbb{R}^3$ is *$\beta$-fat* if each of its four solid angles, at its four vertices, is at least $\beta$; the solid angle at a vertex is the normalized area of the spherical triangle in which the trihedral wedge spanned by the tetrahedron at that vertex meets a unit sphere centred there. The source measures a solid angle in the same way, by the normalized area of the spherical triangle cut out by a sphere centred at the apex (Section 2.1, footnote 1, p. 3). Let $\mathcal T$ be a finite family of tetrahedra, of arbitrary sizes and orientations. Their facets decompose $\mathbb{R}^3$ into the arrangement $\mathcal A(\mathcal T)$, whose vertices, edges, faces and three-dimensional cells are the maximal connected sets contained in the intersection of a fixed subfamily of the facets and meeting no other facet. The *combinatorial complexity* of the union of $\mathcal T$ is the number of vertices, edges and faces of $\mathcal A(\mathcal T)$ on the boundary of the union.

**Theorem (Ezra and Sharir).** For every $\beta>0$ and $\varepsilon>0$, the combinatorial complexity of the union of $n$ $\beta$-fat tetrahedra in $\mathbb{R}^3$ is $O(n^{2+\varepsilon})$, where the constant of proportionality depends on $\varepsilon$ and $\beta$.

## Depends on

- [Solid Angle](../../../../Geometry/euclidean-geometry/solid-and-spherical/solid-angles/solid-angle.md): the normalized solid angle, as a proportion of the unit sphere.

## Proof depends on

- [The union of fat dihedral wedges has at most nearly quadratic complexity](union-of-fat-dihedral-wedges.md)

## Expansion

The source's proof (Section 2) assumes the tetrahedra in general position, which it says involves no loss of generality, citing B. Aronov, M. Sharir and B. Tagansky, “The union of convex polyhedra in three dimensions”, *SIAM J. Comput.* 26 (1997), 1670–1688. Every vertex of the arrangement then lies on exactly three facets, so it suffices to count the vertices of the arrangement on the boundary of the union. The proof partitions space with a curve-sensitive cutting (V. Koltun and M. Sharir, “Curve-sensitive cuttings”, *SIAM J. Comput.* 34 (2005), 863–878) whose cells are triangulated by the Dobkin–Kirkpatrick hierarchical decomposition of convex polytopes. For each tetrahedron $T$, only $O(r\log^2 r)$ cells of a $(1/r)$-cutting meet three or more facets of $T$ (Theorem 2.5, through Lemmas 2.2 to 2.4); in any other cell at most two facets of $T$ cross it, so $T$ acts there as a half-space or a dihedral wedge. A recursion over cuttings (Section 2.3) counts the vertices formed by three wedge-like tetrahedra with [the bound for fat dihedral wedges](union-of-fat-dihedral-wedges.md), and those formed by two of them and one other tetrahedron by a separate argument (Section 2.4). A complete expansion adds pages for the cutting and the hierarchical decomposition, for Theorem 2.5, and for the recursive count.

## Remarks

The source's claims beyond the statement above. Section 2, after Theorem 2.1: “It is relatively easy (using standard techniques; see, e.g., [26]) to construct a set of $n$ $\alpha$-fat tetrahedra that yield $\Omega(n^2 \alpha(n))$ vertices on the boundary of their union (see also [23, 24] for further details).” Section 4 (p. 22): “Yet, there is still a small remaining gap between our upper bound on the complexity of the union of $n$ $\alpha$-fat tetrahedra and the corresponding lower bound $\Omega(n^2 \alpha(n))$ (which we conjecture to be tight). Closing this gap remains a challenging open problem.” In these quotations $\alpha$ is the fatness constant, written $\beta$ on this page, and $\alpha(n)$ is the inverse Ackermann function, in the notation of the source's reference [26], M. Sharir and P. K. Agarwal, *Davenport–Schinzel Sequences and Their Geometric Applications*, Cambridge University Press, 1995.

## Sources

- E. Ezra and M. Sharir, “On the union of fat tetrahedra in three dimensions”, *Journal of the ACM* 57(1) (2009), article 2, doi:[10.1145/1613676.1613678](https://doi.org/10.1145/1613676.1613678): Abstract; read in the [authors' preprint](https://web.archive.org/web/20200709051729/https://www.cs.tau.ac.il/research/esther.ezra/PHD_research/Cubes/Journal/Tetrahedra.pdf), whose numbering this page uses: Section 1 (the arrangement and the complexity of the union, p. 1), Section 2.1 (fat tetrahedra, the normalized solid angle of footnote 1, and the general position assumption, p. 3; Theorem 2.1 and the remark after it, p. 4; the cutting and the hierarchical decomposition, pp. 4–5), Section 2.2 (Lemmas 2.2 to 2.4 and Theorem 2.5, pp. 6–13), Sections 2.3 and 2.4 (pp. 13–20), Section 4 (pp. 22–23) and reference [26].
