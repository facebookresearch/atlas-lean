# TOPP 4: the complexity of the union of fat objects in space

**Question as posed (TOPP 4).** Fix a constant $\kappa\ge1$, the same for every object and every $n$. Call a bounded set in $\mathbb{R}^3$ with nonempty interior *$\kappa$-fat* if the ratio of its circumradius to its inradius is at most $\kappa$. TOPP asks for the complexity of the boundary of the union of $n$ fat objects. In one standard setting that TOPP names, the objects are convex and of constant description complexity: fix the object family as well as $\kappa$, for example each object is a convex set described by a bounded number of polynomial inequalities of bounded degree, with both bounds independent of $n$. What is the worst-case number of boundary faces of all dimensions as $n$ grows?

## Depends on

- [Circumradius of a set in $\mathbb{R}^n$](../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/root-bounds-for-steiner-polynomials/circumradius.md)
- [Inradius of a set in $\mathbb{R}^n$](../../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/root-bounds-for-steiner-polynomials/inradius.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. TOPP 4, Status/Conjectures: “Open. Conjectured to be nearly quadratic, e.g., $O(n^{2+\epsilon})$ for any $\epsilon > 0$.” Under Partial and Related Results it lists, in $\mathbb{R}^3$, an $O(n^{2+\epsilon})$ bound for the union of “$n$ tetrahedra of arbitrary sizes whose solid angles are all bounded below by a fixed positive constant, and hence also $n$ cubes of arbitrary side lengths”. [The bound for fat tetrahedra](union-of-fat-tetrahedra.md) and [the bound for cubes of arbitrary sizes and orientations](union-of-cubes-of-arbitrary-sizes.md) state these results, and [the bound for fat dihedral wedges](union-of-fat-dihedral-wedges.md) states the result their proof rests on. The same list also names the union of $n$ congruent cubes, and of the Minkowski sums of $n$ pairwise-disjoint triangles with the Euclidean unit ball.

Agarwal, Pach and Sharir (Section 3.5, p. 32) state it as an open problem: “Open Problem 6. What is the maximum complexity of the union of $n$ $\alpha$-fat (convex) objects of constant description complexity in $\mathbb{R}^3$?” Ezra and Sharir (Section 4) also state the question for convex objects as an open problem: “Another related problem is to obtain a nearly-quadratic bound on the complexity of the union of $n$ arbitrary $\alpha$-fat convex objects of constant description complexity (that is, convex objects $c$, for which there exist two concentric balls, $B \subseteq c \subseteq B'$, such that the ratio between the radii of $B'$ and $B$ is at most $\alpha$, for some fixed $\alpha > 1$).”

## Sources

- [The Open Problems Project, problem 4](https://topp.openproblem.net/p4), entry revision of 4 December 2026: Statement, Status/Conjectures, and Partial and Related Results.
- P. K. Agarwal, J. Pach and M. Sharir, “State of the union (of geometric objects)”, in J. E. Goodman, J. Pach and R. Pollack (eds.), *Surveys on Discrete and Computational Geometry: Twenty Years Later*, Contemporary Mathematics 453, American Mathematical Society, 2008, 9–48, doi:[10.1090/conm/453/08794](https://doi.org/10.1090/conm/453/08794); read in the [authors' version of 9 July 2007](https://www.cs.tau.ac.il/~michas/union.pdf): Abstract and Section 1, “Preliminaries and notation” (the combinatorial complexity of a union, the number of faces of all dimensions on its boundary, pp. 1 and 6), Section 3.1 (p. 20) and Section 3.5 (fat objects in 3-space, pp. 28–32), with Open Problem 6.
- E. Ezra and M. Sharir, “On the union of fat tetrahedra in three dimensions”, *Journal of the ACM* 57(1) (2009), article 2, doi:[10.1145/1613676.1613678](https://doi.org/10.1145/1613676.1613678); read in the [authors' preprint](https://web.archive.org/web/20200709051729/https://www.cs.tau.ac.il/research/esther.ezra/PHD_research/Cubes/Journal/Tetrahedra.pdf): Section 4 (Conclusions), pp. 22–23.
