# Finite and unrestricted implication of functional and inclusion dependencies are undecidable

Fix a countably infinite value domain. Given a finite schema $S$, a finite set $F$ of [functional and inclusion dependencies](../dependencies-and-the-chase/dependency.md) on $S$, and a dependency $\sigma$ on $S$, no algorithm [decides](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether $F$ [finitely implies](../dependencies-and-the-chase/finitely-implies.md) $\sigma$. With the same input convention, no algorithm decides whether $F$ [implies](../dependencies-and-the-chase/implies.md) $\sigma$ without restriction. In both problems $S$ is part of the input.

## Proof outline

A uniform reduction sends a finite list of word equations and a proposed equation to a schema and a mixed implication input. The unrestricted and finite monoid problems reduce to the corresponding database problems; a decision procedure for either database problem would decide its monoid counterpart.

## Depends on

- [Relational schema](../dependencies-and-the-chase/relational-schema.md)
- [Functional and inclusion dependencies on a schema](../dependencies-and-the-chase/dependency.md)
- [Satisfaction of a schema dependency](../dependencies-and-the-chase/holds-in-2.md)
- [Finite implication of dependencies](../dependencies-and-the-chase/finitely-implies.md)
- [Unrestricted implication of dependencies](../dependencies-and-the-chase/implies.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Word consequences over all monoids are undecidable](../dependencies-and-the-chase/implication-proofs/all-monoid-word-consequences-undecidable.md)
- [Word consequences over finite monoids are undecidable](../dependencies-and-the-chase/implication-proofs/finite-monoid-word-consequences-undecidable.md)
- [Reduction from monoid word consequences to mixed implication](../dependencies-and-the-chase/implication-proofs/monoid-to-mixed-implication.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](https://webdam.di.ens.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995. Theorem 9.2.4 gives the two undecidability results.
