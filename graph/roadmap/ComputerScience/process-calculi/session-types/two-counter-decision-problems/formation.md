# Formation of two-counter session types is undecidable

No multi-stack machine decides, given a finite system of two-counter session equations and a closed identifier $T=X\langle n,m\rangle$, whether $T\ \mathsf{type}_2$ holds. The input is the one-root code, with malformed codes rejected.

Formation concerns the specified root, not all identifiers at all counter values. It requires a constructor to appear after finitely many unfoldings at each point of the session, including inside payloads and along every branch. It does not require the entire session to be finite.

## Depends on

- [Two-counter session types](../two-counter-session-types.md)
- [Inputs to two-counter session judgements](inputs.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) (halting of two-counter machines started with zero counters is undecidable).
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Simon J. Gay, Diogo Poças and Vasco T. Vasconcelos, [*The Different Shades of Infinite Session Types*](https://doi.org/10.1007/978-3-030-99253-8_18), FoSSaCS 2022, published chapter, §2, Figs. 1–3 and the two-counter case, pp. 351–354, for formation; Theorem 4, p. 363, for undecidability.
- The same authors, [*The Different Shades of Infinite Session Types*, extended version, arXiv:2201.08275v1](https://arxiv.org/pdf/2201.08275v1), 2022, §8, p. 31, for the distinct system-wide contractiveness condition, and the proof of Theorem 13, pp. 33–34, for the reduction from reachability of a designated state of a two-counter automaton.
