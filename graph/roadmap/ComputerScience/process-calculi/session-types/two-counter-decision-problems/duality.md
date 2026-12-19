# Duality of two-counter session types is undecidable

No multi-stack machine decides, from a finite system of two-counter session equations and two closed identifiers $T,U$, whether $T\perp_2 U$. In dual sessions termination matches termination, input matches output with equivalent payloads and dual continuations, and external choice matches internal choice on the same labels with dual corresponding branches.

Use the two-root coding, rejecting malformed codes.

## Depends on

- [Two-counter session types](../two-counter-session-types.md)
- [Inputs to two-counter session judgements](inputs.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Equivalence of two-counter session types is undecidable](equivalence.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Simon J. Gay, Diogo Poças and Vasco T. Vasconcelos, [*The Different Shades of Infinite Session Types*](https://doi.org/10.1007/978-3-030-99253-8_18), FoSSaCS 2022, published chapter, §2, Figs. 1–3 and the two-counter case, pp. 351–354, for duality; Theorem 4, p. 363, for undecidability.
- The same authors, [*The Different Shades of Infinite Session Types*, extended version, arXiv:2201.08275v1](https://arxiv.org/pdf/2201.08275v1), 2022, §8, Lemma 8, p. 33, for the construction of a dual type by adjoining dual equations, and the last part of the proof of Theorem 13, p. 34, for the reduction from equivalence.
