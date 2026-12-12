# The finite-shading implication of the grid-to-query reduction

Let $I=(S,F)$ be a grid tiling instance with a finite palette, and let $(\mathcal Q,Q_0)=R(I)$ be the views and target of the grid-to-query map. Lemma 5.7(i) states that if some finite square admits a proper shading, then $\mathcal Q$ does not finitely determine $Q_0$. This is a proof obligation: it requires two finite structures agreeing on every view and differing on the target.

## Depends on

- [Proper shadings of square grids](grid-shadings.md)
- [The map from grid instances to finite path queries](grid-to-query-map.md)
- [Determinacy of a query by views](../determinacy-of-a-query-by-views.md)

## Proof depends on

- [Red–green counterexamples to determinacy](red-green-counterexamples.md)
- [The two red–green grid structures](grid-gadgets.md)

## Expansion

Section 14 proposes copying the given shades to the [marked grid](grid-gadgets.md). To obtain a finite counterexample one still needs a construction satisfying **all** view constraints with different answers to the target. This page does not credit the proposed marked grid with that property.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Lemma 5.7(i), p. 15:9 (restated as Lemma 7.1(i), p. 15:10); the proposed construction in §14, p. 15:17.
