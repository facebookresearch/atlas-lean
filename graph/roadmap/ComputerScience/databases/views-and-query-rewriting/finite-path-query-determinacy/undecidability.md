# Determinacy of finite regular path queries is undecidable

Given a finite alphabet $\Sigma$, a finite set $\mathcal Q$ of finite regular path queries over $\Sigma$, and another finite regular path query $Q_0$ over $\Sigma$, it is undecidable whether $\mathcal Q$ determines $Q_0$. It is also undecidable whether $\mathcal Q$ finitely determines $Q_0$.

In each question the hypothesis on two structures is equality of the answer relations for **each** view, and the conclusion is equality of their answer relations for $Q_0$. The unrestricted question ranges over all pairs of structures and the finite question only over pairs of finite structures.

## Depends on

- [Regular path queries and finite path languages](path-queries.md)
- [Determinacy of a query by views](../determinacy-of-a-query-by-views.md)
- [Decidability by a Turing machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite shadability and absence of any shading are recursively inseparable](tiling-inseparability.md)
- [The two implications of the grid-to-query reduction](reduction-correctness.md)

## Proof sketch

The grid instances in $\mathcal A$ give a finite counterexample; those in $\mathcal B$ give unrestricted determinacy. Unrestricted determinacy implies finite determinacy. Consequently, running a decider for either version on $R(I)$ would distinguish $\mathcal A$ from $\mathcal B$, contradicting their recursive inseparability.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, Theorem 1.1, p. 15:3; §3, p. 15:5; the separation argument following Lemma 5.7, p. 15:9.
