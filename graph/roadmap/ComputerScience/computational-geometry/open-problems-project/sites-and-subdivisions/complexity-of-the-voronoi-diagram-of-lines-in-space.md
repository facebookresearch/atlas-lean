# Complexity of the Voronoi diagram of lines in space

What is the largest [combinatorial complexity of the Euclidean Voronoi diagram](voronoi-diagram-of-lines-in-space.md) of a set of $n$ lines in $\mathbb{R}^3$, as a function of $n$, with distance measured to each whole line?

The same question for closed segments is [asked separately](complexity-of-the-voronoi-diagram-of-segments-in-space.md).

## Depends on

- [Euclidean Voronoi diagram of lines in space](voronoi-diagram-of-lines-in-space.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed asks: "What is the combinatorial complexity of the Voronoi diagram of a set of lines (or line segments) in three dimensions?" (Statement), and it is "Open. Conjectured to be nearly quadratic." (Status/Conjectures). "There is a gap between a lower bound of $\Omega(n^2)$ and an upper bound that is essentially cubic for the Euclidean case (and yet is quadratic for polyhedral metrics). A recent advance shows that the ``level sets'' of the Voronoi diagram of lines, given by the union of a set of cylinders, indeed has near-quadratic complexity" (Partial and Related Results, citations omitted). Park and Han write: "The worst-case complexity of the nearest Voronoi diagram of arbitrary lines in R3 remains open. Aronov [1] gives a quadratic lower bound." and "Sharir [13] bounded the combinatorial complexity of the nearest diagram by $O(n^{3+\varepsilon})$ for every fixed $\varepsilon > 0$" (Section 1). For $n \ge 4$ lines from a single ruling of a smooth doubly ruled real quadric, under their general-position assumptions, they prove that the diagram has "$O(n^2)$ total combinatorial complexity", and that inputs on one ruling of a fixed one-sheeted hyperboloid reach "at least $(n - 2)(n - 3)/2$ distinct regular vertices" (Theorem 1).

## Sources

- [The Open Problems Project, problem 3](https://topp.openproblem.net/p3), source file `Problems/P.000003` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures, and Partial and Related Results.
- E. Park and K. Han, "Quadratic Complexity of Voronoi Diagrams in $\mathbb{R}^3$ for Lines from One Ruling of a Regulus", arXiv:2608.27114v3, 2026, <https://arxiv.org/abs/2608.27114v3>: Section 1 and Theorem 1.
