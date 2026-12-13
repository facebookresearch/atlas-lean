# Regular path queries and finite path languages

Let $\Sigma$ be an alphabet. A structure $D$ is a directed graph with an edge relation $e(x,y)$ for each label $e\in\Sigma$ and two distinguished constants $a,b$. A homomorphism maps vertices to vertices and sends each edge to an edge with the same label between the images of its endpoints. For a word $w=e_1\cdots e_n\in\Sigma^*$, its conjunctive path query asks for endpoints $v_0,v_n$ satisfying

$$
\exists v_1,\ldots,v_{n-1}\; e_1(v_0,v_1)\land\cdots\land e_n(v_{n-1},v_n).
$$

Its canonical path $w[v_0,v_n]$ has the successive vertices and edges displayed in this formula. For a regular language $Q\subseteq\Sigma^*$, the regular path query $Q(D)$ returns the pairs $(u,v)$ joined by a path labeled by a word of $Q$. A *finite regular path query* is one for which the language is finite: it is the union of the conjunctive path queries for its words. Finiteness here concerns $Q$, not $D$.

## Depends on

- [Labeled directed graph](../../../../GraphTheory/directed-graphs/labeled-directed-graphs/labeled-digraph.md)
- [Language denoted by a regular expression](../../../../TheoryOfComputation/regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)

## Proof depends on

None.

## Sources

- G. Głuch, J. Marcinkowski and P. Ostropolski-Nalewaja, [*The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*](https://doi.org/10.4230/LIPIcs.ICDT.2019.15), ICDT 2019, LIPIcs 127, article 15, §3, “Structures”, “Conjunctive path queries” and “Regular path queries”, p. 15:5; §1.2, p. 15:3.
