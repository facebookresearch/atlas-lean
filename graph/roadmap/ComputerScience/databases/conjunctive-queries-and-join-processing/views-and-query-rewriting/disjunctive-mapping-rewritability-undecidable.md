# Disjunctive mapping rewritability is undecidable

It is undecidable whether a union of conjunctive queries over a target schema, together with a disjunctive mapping from a source schema, has a finite complete rewriting as a union of conjunctive queries over the source. The mappings built in the proof are disjunctive datalog: their rules have no existential variables.

**Theorem.** Disjunctive mapping rewritability is undecidable: there is no algorithm that, given disjoint sets of source predicates $\mathcal{S}$ and target predicates $\mathcal{T}$, a disjunctive mapping $\mathcal{M}$ on $(\mathcal{S}, \mathcal{T})$ and a UCQ $\mathcal{Q}$ over $\mathcal{T}$, decides whether $(\mathcal{Q}, \mathcal{M})$ has a UCQ-$\mathcal{S}$-rewriting, in the sense of [Disjunctive mappings and UCQ rewritings over the source](disjunctive-mappings-and-source-rewritings.md).

## Depends on

- [Disjunctive mappings and UCQ rewritings over the source](disjunctive-mappings-and-source-rewritings.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The disjunctive mapping instance associated with a datalog rewriting instance](datalog-to-disjunctive-mapping-instance.md)

## Expansion

The [associated disjunctive mapping instance](datalog-to-disjunctive-mapping-instance.md) specifies the two signatures, the copy and disjunctive mapping rules, and all disjuncts of the target UCQ. The construction uses positive predicate arities; if nullary rule heads are admitted, the empty-frontier case must be reconciled with the requirement that mapping bodies be nonempty.

The correctness obligation is to prove that the Boolean CQ has a UCQ-rewriting under the datalog rules exactly when the constructed target UCQ has a UCQ rewriting over the source. This includes the forward simulation of datalog piece-rewriting, the tagged form of source CQs obtained by piece-rewriting, the reverse passage through closure under rule unfolding, and the use of these facts to transfer finite complete rewritings in both directions.

The starting undecidability argument requires Gaifman, Mairson, Sagiv and Vardi’s undecidability of uniform datalog boundedness, where input databases may contain intensional facts. It also requires the equivalence between uniform boundedness and UCQ-rewritability of every full atomic query, why finitely many constant-free atomic query shapes up to variable renaming suffice for a fixed signature, and why adjoining a fresh answer atom on all answer variables preserves rewritability when passing to a Boolean CQ. The restriction to constant-free rules with atomic heads also needs justification.

## Sources

- Michel Leclère, Marie-Laure Mugnier and Guillaume Pérution-Kihli, "Query Rewriting with Disjunctive Existential Rules and Mappings", in *Proceedings of the 20th International Conference on Principles of Knowledge Representation and Reasoning (KR 2023)*, pp. 429–439, 2023, <https://doi.org/10.24963/kr.2023/42>; read in arXiv:2306.05973v1, <https://arxiv.org/abs/2306.05973v1>: Theorem 6 (Section 5) with its proof sketch and the full proof in the appendix of that version.
