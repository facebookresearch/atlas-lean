# Undecidability of termination compositionality for stateful SOS

Given a primitive recursive presentation of a stateful SOS specification, it is undecidable whether every operation preserves termination equivalence of closed programs. The observation compared at each initial state is divergence or the final state, with no record of intermediate states or running time.

More precisely, no multi-stack machine computes a total function on binary natural numbers that, on every valid presentation code, returns $1$ if and only if termination equivalence is a congruence. This is a uniform problem over presentations, not a claim of undecidability for every fixed signature and state set.

## Depends on

- [Stateful SOS specifications and their transitions](specifications.md)
- [Trace and termination equivalence for stateful SOS](observations.md)
- [Primitive recursive presentations of stateful SOS](presentations.md)
- [Binary encoding of natural numbers](../../../../TheoryOfComputation/algebraic-complexity/integer-multiplication-in-time-o-n-log-n/encode-nat-binary.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Recursive functions are Turing-computable](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)
- [Turing machines running within a time bound](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/verifying-running-time-bounds/turing-machines-running-within-a-time-bound.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Expansion

The proof reduces halting on the empty input for deterministic one-tape Turing machines (Gajser, §2, Lemma 2.5, p. 4) to failure of the congruence, so it needs a page stating that undecidability as a proof prerequisite. A good expansion links such a page under `## Proof depends on`.

## Sources

- S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat, [*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30), FSCD 2022, LIPIcs 228, article 30, §4.3, Theorem 4.12, p. 30:13 (termination case); full proof in the authors' [extended version, arXiv:2202.10866v3](https://arxiv.org/pdf/2202.10866v3), Appendix A, Theorem A.3, p. 25, using the construction and computations of Theorem A.2, pp. 23–25.
- D. Gajser, [*Verifying Time Complexity of Deterministic Turing Machines*](https://arxiv.org/pdf/1307.3648v2), arXiv:1307.3648v2, §2, Lemma 2.5, p. 4 (blank-tape halting). Journal edition: [*Verifying time complexity of Turing machines*](https://doi.org/10.1016/j.tcs.2015.07.028), Theoretical Computer Science 600 (2015), pp. 86–97 (not read; unverified).
