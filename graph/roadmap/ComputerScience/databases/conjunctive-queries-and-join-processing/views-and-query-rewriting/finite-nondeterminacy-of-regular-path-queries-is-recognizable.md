# Finite non-determinacy of regular path queries is recursively enumerable

Consider the instances that consist of a finite alphabet $\Sigma$, finitely many regular expressions over $\Sigma$ for the views $\mathcal Q$, and one regular expression over $\Sigma$ for the query $Q_0$, each read as the regular path query of the [language it denotes](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md), and encoded by finite words; on a graph whose edges are labelled by letters of $\Sigma$, the regular path query of a language returns the pairs of vertices joined by a directed walk whose label word is in the language. The set of the instances for which $\mathcal Q$ does **not** [finitely determine](determinacy-of-a-query-by-views.md) $Q_0$ is [recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md): some machine halts exactly on these instances. So finite determinacy of regular path queries is [co-recognizable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md).

## Depends on

- [Determinacy of a query by views](determinacy-of-a-query-by-views.md)
- [Language denoted by a regular expression](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)
- [Graph databases and regular path queries](../../datalog/graph-databases-and-regular-path-queries.md)

## Proof depends on

- [Listing graph pairs with a common vertex numbering](listing-graph-pairs-with-a-common-vertex-numbering.md)
- [Comparing path answers on numbered graphs](comparing-path-answers-on-numbered-graphs.md)
- [Enumerable languages are recognizable](../../../../TheoryOfComputation/computability/enumerators/tm2-recognizable-of-enumerates.md)

## Expansion

Check the graph-domain convention and input coding against Theorem I.1 and the following remark. Enumerate triples of an instance code, a union size and a table index. Output the instance only if the pair passes the vertex and edge tests, agrees on every view and disagrees on the target. Use full masks if both graphs must have the same vertex set.

## Related topics

- [Determinacy of regular path queries is undecidable](determinacy-of-regular-path-queries-is-undecidable.md)

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, *Can One Escape Red Chains? Regular Path Queries Determinacy is Undecidable*, LICS 2018, <https://doi.org/10.1145/3209108.3209120>, Theorem I.1 and the remark after it, for the statement (not read; unverified). The proof given with this page is derived here.
