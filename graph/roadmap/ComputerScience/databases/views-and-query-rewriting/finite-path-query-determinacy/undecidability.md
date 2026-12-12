# Determinacy of finite regular path queries is undecidable

Theorem 1.1 of Głuch, Marcinkowski and Ostropolski-Nalewaja states the following. Given a finite alphabet $\Sigma$, a finite set $\mathcal Q$ of finite regular path queries over $\Sigma$, and another finite regular path query $Q_0$ over $\Sigma$, it is undecidable whether $\mathcal Q$ determines $Q_0$. It is also undecidable whether $\mathcal Q$ finitely determines $Q_0$. This page records the published statement as a target, not a completed reduction.

In each question the hypothesis on two structures is equality of the answer relations for **each** view, and the conclusion is equality of their answer relations for $Q_0$. The unrestricted question ranges over all pairs of structures and the finite question only over pairs of finite structures.

## Depends on

- [Regular path queries and finite path languages](path-queries.md)
- [Determinacy of a query by views](../determinacy-of-a-query-by-views.md)
- [Decidability by a Turing machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite shadability and absence of any shading are recursively inseparable](tiling-inseparability.md)
- [The finite-shading implication of the grid-to-query reduction](reduction-correctness.md)
- [The proposed grid-to-query map](grid-to-query-map.md)

## Expansion

The proposed separation argument needs a computable reduction that gives finite non-determinacy for the first tiling class and unrestricted determinacy for the second. The finite counterexample construction is an open proof obligation here. The published [grid-to-query map](grid-to-query-map.md) is not credited with the second implication. A settled correction or a different settled proof is needed before the theorem can be treated as ready.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Theorem 1.1, p. 15:3; §3, p. 15:5; the proposed separation argument following Lemma 5.7, p. 15:9.
