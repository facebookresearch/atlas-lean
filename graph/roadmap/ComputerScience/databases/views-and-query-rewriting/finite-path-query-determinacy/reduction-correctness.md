# The two implications of the grid-to-query reduction

Let $I=(S,F)$ be an instance of the grid tiling problem and let $(\mathcal Q,Q_0)=R(I)$ be the views and target produced by the grid-to-query map.

1. If some finite square has a proper shading, then $\mathcal Q$ does **not finitely determine** $Q_0$.
2. If no square grid, finite or infinite, has a proper shading, then $\mathcal Q$ **determines** $Q_0$ on unrestricted structures.

These are the two implications of the reduction; the second hypothesis is not just the absence of a proper finite square.

## Depends on

- [Proper shadings of square grids](grid-shadings.md)
- [The map from grid instances to finite path queries](grid-to-query-map.md)
- [Determinacy of a query by views](../determinacy-of-a-query-by-views.md)

## Proof depends on

- [Red–green counterexamples to determinacy](red-green-counterexamples.md)
- [The terminal grid has no good or ugly requests](terminal-grid-requests.md)
- [Winning Escape characterizes unrestricted non-determinacy](escape-and-determinacy.md)
- [Crocodile can force one of two grid structures](forcing-a-grid.md)
- [A bound on grid size when no proper shading exists](grid-size-obstruction.md)

## Expansion

For the first implication, §14 copies the shades of a finite properly shaded square to a finite red–green counterexample. For the second, §§7–13 give Crocodile’s strategy in Escape; §14 uses the grid-size bound to expose a forbidden path. The construction of the finite witness and the stages that force the grid in the game are separate proof obligations.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Lemma 5.7, p. 15:9 (restated as Lemma 7.1, p. 15:10); §§7–14, especially pp. 15:16–15:17.
