# Query answering over a transitive relation with DIDs and a UCQ is undecidable

Open-world query answering over one transitive relation is undecidable for a fixed set of disjunctive inclusion dependencies and a fixed union of conjunctive queries, even when every relation has arity at most two.

**Theorem.** There are an arity-two signature $\sigma = \sigma_B \sqcup \sigma_D$, in which $\sigma_D$ consists of one distinguished binary relation $S^+$ required to be transitive, a fixed set $\Sigma$ of [disjunctive inclusion dependencies](../disjunctive-inclusion-dependencies.md), and a fixed UCQ $Q$ over $\sigma_B$ such that the following problem is undecidable: given a finite set of facts $F_0$, decide $\mathrm{QA}^{tr}(F_0, \Sigma, Q)$, that is, whether every possibly infinite set of facts $F \supseteq F_0$ that satisfies $\Sigma$ and interprets $S^+$ transitively also satisfies $Q$.

Some dependencies in $\Sigma$ have the distinguished relation in their body and are therefore not base-guarded.

## Depends on

- [Disjunctive inclusion dependencies](../disjunctive-inclusion-dependencies.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Query answering with transitive relations, transitive closure and linear orders](../query-answering-over-transitive-and-ordered-data.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A fixed origin-constrained quadrant tiling problem is undecidable](fixed-origin-quadrant-tiling-undecidable.md)
- [The transitive-DID encoding is equivalent to origin-constrained quadrant tiling](transitive-did-tiling-reduction.md)

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", *Journal of Artificial Intelligence Research* 63 (2018), pp. 191–264, doi:[10.1613/jair.1.11240](https://doi.org/10.1613/jair.1.11240): the UCQ form proved in Sections 6.1.1–6.1.2, pp. 230–231, in the proof of Theorem 6.2.
