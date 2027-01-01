# Projected CQ prefix enumeration and correctness

Let $Q$ be a safe acyclic conjunctive query over a finite instance, with $h \ge 0$ distinct head variables in a
fixed order and active domain of size $A$. The prefix algorithm first tests whether $Q$ has an answer; it
then extends each retained prefix (a partial assignment to the first $j$ head variables) by every
active-domain value and retains exactly the extensions for which the residual query, obtained by fixing
these values (filtering relations and deleting the fixed variables, which preserves the join tree), is
nonempty. Then the retained prefixes at depth $j$ are exactly the restrictions of answers to the first $j$
head variables, and at depth $h$ reconstructing the head (including constants and repeated head terms)
lists every answer exactly once; for $h = 0$ the head is ground and the output is that ground head tuple, which is the empty tuple only when the head
has length $0$, exactly when $Q$ is true; for example $\mathrm{Answer}(c) \mathrel{:-} R(c)$ on $\{R(c)\}$ outputs $(c)$. This is
an original derivation from the acyclic Boolean evaluation result, not a theorem quoted from the cited
source.

## Depends on

- [Characterizations of acyclic database schemas](characterizations-of-acyclic-database-schemas.md)
- [Join tree and its path condition](has-join-tree.md)
- [Answers of a conjunctive query](../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Answer sets for queries with constants in the head and body](../conjunctive-queries/answers-2.md)
- [Range restriction on head variables](../conjunctive-queries/safe.md)
- [Active domain including query constants](../conjunctive-queries/active-domain.md)
- [A fixed order of the distinct head variables by last occurrence](../conjunctive-queries/head-order.md)
- [Head reconstruction with constants and repeated variables](../conjunctive-queries/reconstruct.md)

## Proof depends on

- [Yannakakis' algorithm for acyclic join queries](yannakakis-algorithm-for-acyclic-join-queries.md)
- [Active-domain membership of safe answer entries](../conjunctive-queries/mem-active-domain-of-mem-answers.md)
- [Safe query answers as reconstructions of head valuations](../conjunctive-queries/mem-answers-iff-reconstruct.md)

## Expansion

A residual-query lemma is still needed: fixing a head prefix preserves the join tree, and the residual
query is nonempty if and only if that prefix extends to a satisfying assignment.

This page becomes ready once a published source states this prefix enumeration, its prefix invariant and its
call count; the cited source gives output-polynomial evaluation of acyclic queries by Yannakakis' method, not this
enumerator.

## Sources

- Hypertree Decompositions and Tractable Queries (Gottlob, Leone, Scarcello), arXiv cs/9812022v1 manuscript — Authors' arXiv manuscript cs/9812022v1, Section 1.2, item (3) (output-polynomial evaluation of acyclic queries, credited to Yannakakis), as context; the prefix enumerator is not the source's algorithm. <https://arxiv.org/pdf/cs/9812022>
