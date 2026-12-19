# Equivalence of two-counter session types is undecidable

Given a finite system of two-counter session equations and two closed identifiers $T$ and $U$, no multi-stack machine decides $T\simeq_2 U$. Equivalence compares the unfolded sessions: termination must match termination, messages must agree in direction with equivalent payloads and continuations, and choices must agree in kind and label set with equivalent corresponding branches.

Use the two-root coding and reject malformed codes.

## Depends on

- [Two-counter session types](../two-counter-session-types.md)
- [Inputs to two-counter session judgements](inputs.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) (halting of two-counter machines started with zero counters is undecidable).
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Simon J. Gay, Diogo Poças and Vasco T. Vasconcelos, [*The Different Shades of Infinite Session Types*](https://doi.org/10.1007/978-3-030-99253-8_18), FoSSaCS 2022, published chapter, §2, Figs. 1–3 and the two-counter case, pp. 351–354, for equivalence; Theorem 4, p. 363, for undecidability.
- The same authors, [*The Different Shades of Infinite Session Types*, extended version, arXiv:2201.08275v1](https://arxiv.org/pdf/2201.08275v1), 2022, §8, proof of Theorem 13, pp. 33–34, for the roots built from a two-counter automaton and the reduction through contractiveness on those roots.
