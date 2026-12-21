# Undecidability of supported certain answers with TGDs alone

There exist a fixed data exchange setting $\mathcal S$ with only tuple-generating dependencies and a fixed
Boolean first-order query $Q$ on the target such that $\mathrm{SCert}(\mathcal S,Q)$ is undecidable.
No algorithm can decide, given a source database $I$, whether $Q$ is true on every supported solution for $I$.

## Remarks

The source's claims beyond the statement above.

For the restriction to weakly acyclic settings, see the [tight coNP bounds](weakly-acyclic-supported-answers.md)
of Calautti et al. (§4, Theorems 7–8, pp. 11–13).

## Depends on

- [Supported solutions and certain answers in data exchange](supported-solution-semantics.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Embedding a partial multiplication table in a finite semigroup is undecidable](embedding-partial-multiplication-tables.md)
- [A Boolean query for violations of the semigroup table laws](semigroup-table-violation-query.md)
- [Finite semigroup embedding as failure of a supported certain answer](finite-embedding-to-supported-noncertainty.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, *Querying Data Exchange Settings Beyond Positive Queries*, Theory and Practice of Logic Programming 24(2) (2024), 250–278, [authors' version, arXiv:2307.03071v1](https://arxiv.org/abs/2307.03071v1), §4, SCERT, p. 9, Theorem 6 and its Boolean query, pp. 10–11, and Theorems 7–8, pp. 11–13.
