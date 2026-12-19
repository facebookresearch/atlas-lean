# Complexity of the Voronoi diagram of lines in space

What is the largest [combinatorial complexity of the Euclidean Voronoi diagram](voronoi-diagram-of-lines-in-space.md) of a set of $n$ lines in $\mathbb{R}^3$, as a function of $n$, with distance measured to each whole line?

The same question for closed segments is [asked separately](complexity-of-the-voronoi-diagram-of-segments-in-space.md).

## Depends on

- [Euclidean Voronoi diagram of lines in space](voronoi-diagram-of-lines-in-space.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "What is the combinatorial complexity of the Voronoi diagram of a set of lines (or line segments) in three dimensions?" (TOPP, Statement), and it is "Open. Conjectured to be nearly quadratic." (TOPP, Status/Conjectures). "There is a gap between a lower bound of $\Omega(n^2)$ and an upper bound that is essentially cubic for the Euclidean case (and yet is quadratic for polyhedral metrics). A recent advance shows that the “level sets” of the Voronoi diagram of lines, given by the union of a set of cylinders, indeed has near-quadratic complexity" (TOPP, Partial and Related Results, citations omitted). Papadopoulou and Wang write: "The combinatorial complexity of the classical Voronoi diagram of $n$ lines (or line segments) in $\mathbb{R}^3$ is a well-known outstanding open problem [19]. There is a gap of an order of magnitude between the $\Omega(n^2)$ lower bound [2] and the only known $O(n^{3+\varepsilon})$ upper bound by Sharir [21]." (SoCG 2026, Section 1). For $n \ge 4$ lines from a single ruling of a smooth doubly ruled real quadric, under their general-position assumptions, Park and Han state that the diagram has "$O(n^2)$ total combinatorial complexity", and that inputs on one ruling of a fixed one-sheeted hyperboloid reach "at least $(n - 2)(n - 3)/2$ distinct regular vertices" (Theorem 1). Park and Han's paper is an unrefereed preprint.

## Sources

- [The Open Problems Project, problem 3](https://topp.openproblem.net/p3), source file `Problems/P.000003` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results; its citations there are M. Sharir, "Almost tight upper bounds for lower envelopes in higher dimensions", *Discrete Comput. Geom.* 12 (1994), for the essentially cubic bound; J.-D. Boissonnat, M. Sharir, B. Tagansky and M. Yvinec, "Voronoi diagrams in higher dimensions under certain polyhedral distance functions", *Discrete Comput. Geom.* 19 (1998), for polyhedral metrics; and P. K. Agarwal and M. Sharir, "Pipes, cigars, and kreplach: the union of Minkowski sums in three dimensions", *Discrete Comput. Geom.* 24 (2000), for the union of cylinders.
- E. Papadopoulou and Z. Wang, "The Voronoi Diagram of Four Lines in $\mathbb{R}^3$", *42nd International Symposium on Computational Geometry* (SoCG 2026), LIPIcs 367, Article 84, doi:[10.4230/LIPIcs.SoCG.2026.84](https://doi.org/10.4230/LIPIcs.SoCG.2026.84), Section 1; its references [2] and [21] are B. Aronov, "A lower bound on Voronoi diagram complexity", *Inform. Process. Lett.* 83(4) (2002), 183–185, doi:[10.1016/S0020-0190(01)00336-2](https://doi.org/10.1016/S0020-0190%2801%2900336-2), and Sharir (1994) above.
- E. Park and K. Han, "Quadratic Complexity of Voronoi Diagrams in $\mathbb{R}^3$ for Lines from One Ruling of a Regulus", arXiv:2608.27114v3, 2026, <https://arxiv.org/abs/2608.27114v3>: Theorem 1.
