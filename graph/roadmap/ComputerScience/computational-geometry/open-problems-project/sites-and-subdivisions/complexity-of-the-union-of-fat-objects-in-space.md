# TOPP 4: the complexity of the union of fat objects in space

**Question as posed (TOPP 4).** Fix a constant $\kappa\ge1$, the same for every object and every $n$. Call a bounded set in $\mathbb{R}^3$ with nonempty interior *$\kappa$-fat* if the ratio of its circumradius to its inradius is at most $\kappa$. What is the complexity of the union of $n$ $\kappa$-fat objects in $\mathbb{R}^3$, as $n$ grows?

TOPP does not define the complexity of a union at either pinned revision. Agarwal, Pach and Sharir take the combinatorial complexity of a union of semi-algebraic objects to be the number of faces, of all dimensions, on its boundary (Section 1, p. 6), and they pose the question for fat convex objects of constant description complexity (Open Problem 6, quoted under Remarks), the setting that TOPP's entry revision of 4 December 2026 calls a standard one.

## Depends on

- [Circumradius of a set in $\mathbb{R}^n$](../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/root-bounds-for-steiner-polynomials/circumradius.md)
- [Inradius of a set in $\mathbb{R}^n$](../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/root-bounds-for-steiner-polynomials/inradius.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. TOPP 4 at revision e82a6ed, Status/Conjectures: “Open. Conjectured to be nearly quadratic.” Partial and Related Results: “The Minkowski sum of polyhedra of $n$ vertices with the (Euclidean) unit ball has complexity $O(n^{2+\epsilon})$ [as-pckum-99], as does the union of $n$ congruent cubes [pss-ucc3d-01]. It is widely believed the same should hold true for *fat* objects, those with a bounded ratio of circumradius to inradius, as it does in $\mathbb{R}^2$ [es-cufop-00].” TOPP's entry revision of 4 December 2026 adds to the statement “For example, one standard setting [es-cufop-00, aps-sugo-08] considers convex objects of constant description complexity with a bounded ratio of circumradius to inradius.”, and among its partial results it lists the bounds stated as [The union of fat tetrahedra has at most nearly quadratic complexity](union-of-fat-tetrahedra.md) and [The union of cubes of arbitrary sizes and orientations has at most nearly quadratic complexity](union-of-cubes-of-arbitrary-sizes.md). Agarwal, Pach and Sharir, Section 3.5 (p. 32): “Open Problem 6. What is the maximum complexity of the union of $n$ $\alpha$-fat (convex) objects of constant description complexity in $\mathbb{R}^3$?” Ezra and Sharir, Section 4: “Another related problem is to obtain a nearly-quadratic bound on the complexity of the union of $n$ arbitrary $\alpha$-fat convex objects of constant description complexity (that is, convex objects $c$, for which there exist two concentric balls, $B \subseteq c \subseteq B'$, such that the ratio between the radii of $B'$ and $B$ is at most $\alpha$, for some fixed $\alpha > 1$).”

## Sources

- [The Open Problems Project, problem 4](https://topp.openproblem.net/p4), numbered source file [Problems/P.000004 at revision e82a6ed](https://github.com/edemaine/topp/blob/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems/P.000004) (entry revisions of J. O’Rourke, 1 Aug. 2001 and 1 Jan. 2003): Statement, Status/Conjectures, and Partial and Related Results; and the same file [at revision 075a5b9](https://github.com/edemaine/topp/blob/075a5b9b293e1c7c726b98ca8c7c13192f8f5964/Problems/P.000004) (entry revision of R. Pinho and E. Demaine, 4 Dec. 2026): Statement, and Partial and Related Results.
- P. K. Agarwal, J. Pach and M. Sharir, “State of the union (of geometric objects)”, in J. E. Goodman, J. Pach and R. Pollack (eds.), *Surveys on Discrete and Computational Geometry: Twenty Years Later*, Contemporary Mathematics 453, American Mathematical Society, 2008, 9–48, doi:[10.1090/conm/453/08794](https://doi.org/10.1090/conm/453/08794); read in the [authors' version of 9 July 2007](https://www.cs.tau.ac.il/~michas/union.pdf): Abstract and Section 1, “Preliminaries and notation” (the combinatorial complexity of a union, the number of faces of all dimensions on its boundary, pp. 1 and 6), Section 3.1 (p. 20) and Section 3.5 (fat objects in 3-space, pp. 28–32), with Open Problem 6.
- E. Ezra and M. Sharir, “On the union of fat tetrahedra in three dimensions”, *Journal of the ACM* 57(1) (2009), article 2, doi:[10.1145/1613676.1613678](https://doi.org/10.1145/1613676.1613678); read in the [authors' preprint](https://web.archive.org/web/20200709051729/https://www.cs.tau.ac.il/research/esther.ezra/PHD_research/Cubes/Journal/Tetrahedra.pdf): Section 4 (Conclusions), pp. 22–23.
