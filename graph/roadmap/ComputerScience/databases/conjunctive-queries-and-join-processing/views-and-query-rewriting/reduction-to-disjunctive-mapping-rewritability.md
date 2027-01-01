# Reducing UCQ-rewritability with datalog rules to disjunctive mapping rewritability

A Boolean conjunctive query with conjunctive datalog rules is UCQ-rewritable exactly when an explicitly built pair of a disjunctive mapping and a union of conjunctive queries has a UCQ-rewriting over the source.

Use the terms of [Disjunctive mappings and UCQ rewritings over the source](disjunctive-mappings-and-source-rewritings.md). Let $\mathcal P$ be a finite set of predicates of positive arity, $\mathcal R$ a finite set of conjunctive datalog rules over $\mathcal P$ without constants and with atomic heads, and $Q$ a Boolean conjunctive query over $\mathcal P$. Let $\mathcal S$ and $\mathcal T$ be the source and target signatures, $\mathcal M = \mathcal M_{Q,\mathcal R}$ the mapping and $\mathcal Q = \mathcal Q_{Q,\mathcal R}$ the UCQ of [the disjunctive mapping instance associated with $Q$ and $\mathcal R$](datalog-to-disjunctive-mapping-instance.md).

**Theorem.** $(Q, \mathcal R)$ is UCQ-rewritable if and only if $(\mathcal Q, \mathcal M)$ has a UCQ-$\mathcal S$-rewriting. The mapping and the UCQ are computable from $Q$ and $\mathcal R$.

For predicates of positive arity, this reduces the problem of [UCQ-rewritability of a conjunctive query with datalog rules](ucq-rewritability-with-datalog-rules-undecidable.md) to disjunctive mapping rewritability.

## Expansion

A good expansion first checks the mapping, the UCQ and the equivalence against the proof of Theorem 6 in Section 5 and in Appendix C of arXiv:2306.05973v1. It then adds a page for each of the three lemmas, Lemmas 6 to 8, from which that appendix proves the equivalence, and links them under the proof dependencies.

The correctness obligation is to prove that the Boolean CQ has a UCQ-rewriting under the datalog rules exactly when the constructed target UCQ has a UCQ rewriting over the source. This includes the forward simulation of datalog piece-rewriting, the tagged form of source CQs obtained by piece-rewriting, the reverse passage through closure under rule unfolding, and the use of these facts to transfer finite complete rewritings in both directions.

## Depends on

- [Disjunctive mappings and UCQ rewritings over the source](disjunctive-mappings-and-source-rewritings.md)
- [The disjunctive mapping instance associated with a datalog rewriting instance](datalog-to-disjunctive-mapping-instance.md)

## Proof depends on

The three lemmas behind the equivalence, described under Expansion.

## Sources

- Michel Leclère, Marie-Laure Mugnier and Guillaume Pérution-Kihli, "Query Rewriting with Disjunctive Existential Rules and Mappings", in *Proceedings of the 20th International Conference on Principles of Knowledge Representation and Reasoning (KR 2023)*, pp. 429–439, 2023, <https://doi.org/10.24963/kr.2023/42>; arXiv:2306.05973v1, <https://arxiv.org/abs/2306.05973v1>, Section 5, proof of Theorem 6, and the full proof in Appendix C of that version (not read; unverified).
