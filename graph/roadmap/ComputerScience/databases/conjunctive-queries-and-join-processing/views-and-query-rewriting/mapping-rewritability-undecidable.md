# Disjunctive mapping rewritability is undecidable

It is undecidable whether a union of conjunctive queries over a target schema, together with a disjunctive mapping from a source schema, has a finite complete rewriting as a union of conjunctive queries over the source. The mappings built in the proof are disjunctive datalog: their rules have no existential variables.

**Theorem.** Disjunctive mapping rewritability is undecidable: there is no algorithm that, given disjoint sets of source predicates $\mathcal{S}$ and target predicates $\mathcal{T}$, a disjunctive mapping $\mathcal{M}$ on $(\mathcal{S}, \mathcal{T})$ and a UCQ $\mathcal{Q}$ over $\mathcal{T}$, decides whether $(\mathcal{Q}, \mathcal{M})$ has a UCQ-$\mathcal{S}$-rewriting, in the sense of [Disjunctive mappings and UCQ rewritings over the source](disjunctive-mappings-and-source-rewritings.md).

## Expansion

A good expansion first checks the theorem against Theorem 6 in Section 5 of arXiv:2306.05973v1. What is still to be broken down is the use of the two results listed first
under Proof depends on as statements about machines. It needs a page for the encoding of pairs of a mapping and a union of conjunctive queries, and of pairs of a query
and a set of datalog rules, as inputs, and one for the computability of the reduction on these encodings.

The [associated disjunctive mapping instance](datalog-to-disjunctive-mapping-instance.md) specifies the two signatures, the copy and disjunctive mapping rules, and all disjuncts of the target UCQ. The construction uses positive predicate arities; if nullary rule heads are admitted, the empty-frontier case must be reconciled with the requirement that mapping bodies be nonempty.

## Depends on

- [Disjunctive mappings and UCQ rewritings over the source](disjunctive-mappings-and-source-rewritings.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [UCQ-rewritability of a conjunctive query with datalog rules is undecidable](ucq-rewritability-with-datalog-rules-undecidable.md)
- [Reducing UCQ-rewritability with datalog rules to disjunctive mapping rewritability](reduction-to-disjunctive-mapping-rewritability.md): the reduction is computable, so a decision procedure for disjunctive mapping rewritability would decide the problem above
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [The disjunctive mapping instance associated with a datalog rewriting instance](datalog-to-disjunctive-mapping-instance.md)

## Sources

- Michel Leclère, Marie-Laure Mugnier and Guillaume Pérution-Kihli, "Query Rewriting with Disjunctive Existential Rules and Mappings", in *Proceedings of the 20th International Conference on Principles of Knowledge Representation and Reasoning (KR 2023)*, pp. 429–439, 2023, <https://doi.org/10.24963/kr.2023/42>; arXiv:2306.05973v1, <https://arxiv.org/abs/2306.05973v1>, Theorem 6 in Section 5 (not read; unverified).
