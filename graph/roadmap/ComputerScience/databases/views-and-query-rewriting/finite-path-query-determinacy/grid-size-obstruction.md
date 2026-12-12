# A bound on grid size when no proper shading exists

Let $I$ be a grid instance in the finite-query reduction. If $I$ has no proper shading of any square grid, then there is a natural number $m$ such that, for every $k\ge m$, the square of side length $k$ has no shading satisfying the horizontal and vertical label requirements, the gray bottom-left horizontal edge requirement, and the exclusion of forbidden two-edge paths. The black upper-right vertical edge requirement is **not** imposed in this conclusion.

## Depends on

- [Proper shadings of square grids](grid-shadings.md)

## Proof depends on

- [König’s lemma for finitely branching graphs](../../../concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Expansion

The source invokes König’s lemma: a proof must exhibit the finitely branching choices of compatible partial shadings. Definition 5.4 specifies a set of shades but does not give its input encoding; the finite presentation used for the reduction must be accounted for here.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Lemma 14.1 and its preceding explanation, p. 15:16.
