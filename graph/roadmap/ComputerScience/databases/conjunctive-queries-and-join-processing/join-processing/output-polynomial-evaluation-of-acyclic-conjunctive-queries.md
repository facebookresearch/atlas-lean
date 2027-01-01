# Output-polynomial evaluation of acyclic conjunctive queries

A [conjunctive query](../conjunctive-queries/query.md), with variables and constants allowed in its head and in its body, is [safe](../conjunctive-queries/safe.md) if every variable of its head occurs in its body, and
*acyclic* if its hypergraph, with the variables as vertices and the variable sets of the body atoms as hyperedges, has a [join tree](has-join-tree.md). Its [answer set](../conjunctive-queries/answers-2.md) $Q(D)$ on an instance $D$ is the
set of the head tuples evaluated at the assignments of values to the variables that satisfy every body atom in $D$. There is an algorithm that, given a safe acyclic conjunctive query $Q$ with at least one body atom and a
finite relational instance $D$, computes $Q(D)$ in time polynomial in

$$
\lVert Q \rVert + \lVert D \rVert + \lVert Q(D) \rVert,
$$

where $\lVert \cdot \rVert$ is the length of an encoding. The time is measured on a [word RAM](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md), and no join tree is part of the input.

## Depends on

- [Query](../conjunctive-queries/query.md)
- [Answers](../conjunctive-queries/answers-2.md)
- [Range restriction](../conjunctive-queries/safe.md)
- [Characterizations of acyclic database schemas](characterizations-of-acyclic-database-schemas.md)
- [Join tree](has-join-tree.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Conjunctive query answers as a projection of a join](conjunctive-query-answers-as-a-projected-join.md)
- [Join trees of acyclic conjunctive queries can be computed in linear time](../tractable-conjunctive-queries/join-processing-proof-ingredients/join-trees-of-acyclic-cqs-in-linear-time.md)
- [Yannakakis' algorithm for acyclic join queries](yannakakis-algorithm-for-acyclic-join-queries.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition), Corollary 6.4.6 and its proof, p. 134 (a projection of an acyclic join is computed in time polynomial in the query, the input and the output; credited to Yannakakis in the bibliographic notes, p. 136). <http://webdam.inria.fr/Alice/pdfs/all.pdf>
- G. Gottlob, N. Leone and F. Scarcello, "Hypertree decompositions and tractable queries", authors' manuscript arXiv:cs/9812022v1, Section 1.2, item (3) (output-polynomial evaluation of acyclic conjunctive queries, credited there to Yannakakis) (not read; unverified). <https://arxiv.org/pdf/cs/9812022>
