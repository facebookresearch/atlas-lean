# Undecidability of bounded asynchronous session subtyping

No multi-stack Turing machine decides, given a pair of closed, guarded binary session types $T,S$, whether there exists a natural number $k$ with $T\le_k S$. A single $k$ must bound the depth of every anticipation context in one witnessing relation, which must also satisfy the no-orphan-message condition. The input is just the code of the pair, as in [Bounds on output anticipation in asynchronous subtyping](anticipation-bounds.md). Invalid codes are rejected.

Undecidability already holds with $T$ single-out, $S$ single-in and recursion guarded by inputs in both types: each bound variable occurrence must be inside a branching in the body of its binder. For this restricted problem reject codes outside the stated fragment. Neither single-out on both sides nor single-in on both sides is required.

## Depends on

- [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md)
- [Bounds on output anticipation in asynchronous subtyping](anticipation-bounds.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bounded non-termination is undecidable for queue machines](undecidable-bounded-queue-runs.md)
- [From bounded queue runs to bounded asynchronous subtyping](bounded-queue-reduction.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, *On the Boundary between Decidability and Undecidability of Asynchronous Session Subtyping*, [author's accepted manuscript](https://cris.unibo.it/handle/11585/620965) and [arXiv:1703.00659v3](https://arxiv.org/pdf/1703.00659v3), Definitions 2.4, 2.11 and 2.12 (relation), Corollary 4.6 (undecidability), Figure 3 and Theorem 4.5 (the pairs used in the reduction), Appendix C.1 (proof). Publisher edition: [*Theoretical Computer Science* 722 (2018), 19–51](https://doi.org/10.1016/j.tcs.2018.02.010) (not read; unverified).
