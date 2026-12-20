# Determinacy of finite regular path queries is undecidable

Let $\Sigma$ be a finite alphabet. A graph over $\Sigma$ has a vertex set and, for each $s\in\Sigma$, a binary edge relation $E_s$. A word $w=s_1\cdots s_n$ matches a pair $(u,v)$ if there is a directed walk from $u$ to $v$ with those successive edge labels. For $n=0$, the empty word matches exactly the pairs $(u,u)$. A finite language $L\subseteq\Sigma^*$ defines a binary query: $L(D)$ is the set of pairs matched by at least one word of $L$ in the graph $D$. The empty language gives the empty relation. Each such query is a finite union of conjunctive path queries, with equality for the empty word if it is allowed.

A finite family $\mathcal Q$ of these queries determines another such query $Q_0$ if, for every pair of graphs $D_1,D_2$ over $\Sigma$, equality $L(D_1)=L(D_2)$ for all $L\in\mathcal Q$ implies $Q_0(D_1)=Q_0(D_2)$. In finite determinacy the graphs are both required to be finite; in unrestricted determinacy infinite graphs are also allowed.

**Theorem (Głuch, Marcinkowski and Ostropolski-Nalewaja).** Given $\Sigma$, a finite family $\mathcal Q$ of finite languages over $\Sigma$, and a finite language $Q_0$ over $\Sigma$, deciding whether $\mathcal Q$ determines $Q_0$ is undecidable in both the finite and unrestricted versions. In fact, the reduction uses only languages contained in $\Sigma^+$, the set of nonempty words, so the result does not depend on allowing the empty word.

## Proof

Let $\mathcal A$ be the grid-shading instances admitting a proper shading of some finite square, and $\mathcal B$ the instances admitting no proper shading of any finite square or of the infinite quarter-plane grid. These sets have no decidable separator. The reduction maps each instance in $\mathcal A$ to one with a finite counterexample to determinacy, and each instance in $\mathcal B$ to one with unrestricted determinacy. A finite counterexample also refutes unrestricted determinacy, and unrestricted determinacy implies finite determinacy. Thus a decider for either version would give a decidable separator: take the grid instances on which the decider answers no. This set contains $\mathcal A$ and is disjoint from $\mathcal B$.

## Remarks

A walk in an acyclic directed graph cannot repeat a vertex. Thus the all-path and simple-path interpretations agree on the acyclic graphs used in the construction. The finite-language theorem strengthens [undecidability for arbitrary regular path queries](determinacy-of-regular-path-queries-is-undecidable.md). It does not contradict the decidability result discussed in Section 1.1 for the case where every view language and the target language consist of a single word.

## Depends on

- [Determinacy of a query by views](determinacy-of-a-query-by-views.md)
- [Finite determinacy of a query by views](../finite-determinacy-of-queries-by-views/finitely-determines.md)
- [Language denoted by a regular expression](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)
- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite and impossible grid shadings are recursively inseparable](finite-and-impossible-grid-shadings-are-inseparable.md)
- [Reduction from grid shading to finite path-query determinacy](grid-shading-to-finite-path-query-determinacy.md)

## Sources

- Grzegorz Głuch, Jerzy Marcinkowski and Piotr Ostropolski-Nalewaja, *The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*, ICDT 2019, LIPIcs 127, pp. 15:1–15:18, <https://doi.org/10.4230/LIPIcs.ICDT.2019.15>. In <https://arxiv.org/html/1808.07767v2>, Theorem 1.1, Sections 1.1–1.2 and 3, and the separator argument following Lemma 5.3.
