# Query answering over a transitive relation with DIDs and a CQ is undecidable

Open-world query answering over one transitive relation is undecidable for a fixed set of disjunctive inclusion dependencies and one fixed conjunctive query.

**Theorem.** There are a signature $\sigma = \sigma_B \sqcup \sigma_D$, in which $\sigma_D$ consists of one distinguished binary relation $S^+$ required to be transitive, a fixed set $\Sigma$ of [disjunctive inclusion dependencies](../disjunctive-inclusion-dependencies.md), and a fixed CQ $Q$ over $\sigma_B$ such that the following problem is undecidable: given a finite set of facts $F_0$, decide $\mathrm{QA}^{tr}(F_0, \Sigma, Q)$. Every relation of $\sigma$ has arity at most two except two ternary base relations.

Theorem 6.2 of the source states an arity-two signature and a CQ. Its main proof establishes the arity-two result with a UCQ; the Appendix E translation to a CQ adds a Boolean position to the successor relation and adds the ternary $\mathrm{Or}$ relation. The theorem above records the arities established by that construction.

## Depends on

- [Disjunctive inclusion dependencies](../disjunctive-inclusion-dependencies.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Query answering with transitive relations, transitive closure and linear orders](../query-answering-over-transitive-and-ordered-data.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Query answering over a transitive relation with DIDs and a UCQ is undecidable](owqa-transitive-dids-ucq-undecidable.md)
- [The transitive-DID tiling reduction can use a conjunctive query](transitive-did-ucq-to-cq-reduction.md)

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", *Journal of Artificial Intelligence Research* 63 (2018), pp. 191–264, doi:[10.1613/jair.1.11240](https://doi.org/10.1613/jair.1.11240): Theorem 6.2 and its proof in Sections 6.1.1–6.1.2, pp. 230–231, together with Lemma E.6 and Appendix E.5.1, pp. 258–261.
