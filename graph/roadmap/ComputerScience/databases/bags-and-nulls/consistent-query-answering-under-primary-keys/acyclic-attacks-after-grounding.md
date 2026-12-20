# Grounding a variable preserves attack-graph acyclicity

Let $q$ be a self-join-free Boolean conjunctive query over a finite relational schema with one primary key per relation. Let $x$ be a variable occurring in $q$, and let $a$ be any constant, whether or not it occurs in $q$. Write $q[x\mapsto a]$ for the query obtained by replacing every occurrence of $x$ in every atom by $a$, leaving the relation symbols and key positions unchanged. If the attack graph of $q$ has no directed cycle, then the attack graph of $q[x\mapsto a]$ has no directed cycle.

## Depends on

- [Schema](../../conjunctive-queries-and-join-processing/conjunctive-queries/schema.md)
- [Attack graph of a self-join-free Boolean conjunctive query](conjunctive-query-attack-graph.md)

## Proof depends on

None.

## Sources

- Paraschos Koutris and Jef Wijsen, "A Trichotomy in the Data Complexity of Certain Query Answering for Conjunctive Queries", PODS (2015), full version arXiv:1501.07864v1, Section 4, Lemma 5(1), p. 6, and Appendix A.3, p. 26.
