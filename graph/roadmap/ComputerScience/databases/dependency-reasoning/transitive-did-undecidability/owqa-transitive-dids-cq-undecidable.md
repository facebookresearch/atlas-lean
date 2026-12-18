# Query answering over a transitive relation with disjunctive inclusion dependencies and a conjunctive query is undecidable

Open-world query answering over one transitive relation is undecidable for a fixed set of disjunctive inclusion dependencies and one fixed conjunctive query.

**Theorem.** There are a signature $\sigma = \sigma_B \sqcup \sigma_D$, in which $\sigma_D$ consists of one distinguished binary relation $S^+$ required to be transitive, a fixed set $\Sigma$ of [disjunctive inclusion dependencies](../disjunctive-inclusion-dependencies.md), and a fixed conjunctive query $Q$ over $\sigma_B$ such that the following problem is undecidable: given a finite set of facts $F_0$, decide $\mathrm{QA}^{tr}(F_0, \Sigma, Q)$, that is, whether every possibly infinite set of facts $F \supseteq F_0$ that satisfies $\Sigma$ and interprets $S^+$ transitively also satisfies $Q$. Every relation of $\sigma$ has arity at most two except two ternary base relations.

## Remarks

The source's claims beyond the statement above. "Theorem 6.2. There is an arity-two signature $\sigma = \sigma_B \cup \sigma_D$ with a single distinguished relation $S^+$ in $\sigma_D$, a set $\Sigma$ of DIDs on $\sigma$, a CQ $Q$ on $\sigma_B$, such that the following problem is undecidable: given a finite set of facts $F_0$, decide $\mathrm{QA}^{tr}(F_0, \Sigma, Q)$." (Section 6.1, p. 230.)

## Expansion

This page becomes ready once the proof prerequisite below has a page, linked under `## Proof depends on`.

- Proof prerequisite: the undecidability of the [origin-constrained infinite tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/origin-constrained-quadrant-tiling.md) for one fixed set of colors and fixed forbidden-pair sets, with the prefix as the only input, from a source that settles it with a locator, such as the theorem of Börger, Grädel and Gurevich (1997) that the source credits (Section 6, p. 229).

## Depends on

- [Disjunctive inclusion dependencies](../disjunctive-inclusion-dependencies.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Query answering with transitive relations, transitive closure and linear orders](../query-answering-over-transitive-and-ordered-data.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Query answering over a transitive relation with disjunctive inclusion dependencies and a union of conjunctive queries is undecidable](owqa-transitive-dids-ucq-undecidable.md)
- [The tiling encoding over a transitive relation can use one conjunctive query](transitive-did-ucq-to-cq-reduction.md)
- [Encoding quadrant tiling with disjunctive inclusion dependencies over a transitive relation](transitive-did-tiling-reduction.md)

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", *Journal of Artificial Intelligence Research* 63 (2018), pp. 191–264, doi:[10.1613/jair.1.11240](https://doi.org/10.1613/jair.1.11240): Theorem 6.2 and its proof in Sections 6.1.1–6.1.2, pp. 230–231, together with Lemma E.6 and Appendix E.5.1, pp. 258–261.
