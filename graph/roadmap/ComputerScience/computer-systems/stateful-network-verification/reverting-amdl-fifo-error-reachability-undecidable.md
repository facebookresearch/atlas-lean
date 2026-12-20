# Error reachability is undecidable for reverting AMDL networks with FIFO channels

**Theorem (Alpernas et al.).** No multi-stack Turing machine solves the following problem on all well-formed inputs, even when every middlebox table comes from the relation-state semantics of a program in the Abstract Middlebox Definition Language (AMDL).

Use the binary encoding in [Error reachability under ordered reverting semantics](ordered-reverting-error-reachability.md). The machine must halt on every binary string and, on every such network description, answer yes exactly when some finite run reaches a middlebox error. Either answer is allowed outside the specified class. The input gives the initial states but no bound on channel lengths. Each reset restores just one of those states, not the queues.

## Depends on

- [Error reachability under ordered reverting semantics](ordered-reverting-error-reachability.md)
- [Relation states and transitions of AMDL middleboxes](amdl-relation-effect-semantics.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [One perfect FIFO channel simulates a Turing machine](../../concurrent-systems-and-protocols/distributed-execution-models/communicating-finite-state-machines/one-perfect-fifo-channel-simulates-a-turing-machine.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- K. Alpernas, R. Manevich, A. Panda, M. Sagiv, S. Shenker, S. Shoham and Y. Velner, [*Abstract Interpretation of Stateful Networks*](https://arxiv.org/pdf/1708.05904v3), arXiv:1708.05904v3, §2, pp. 4–6 and Appendix C.1, pp. 25–26 (AMDL relation states and transitions); §3.2, Definition 4, p. 11 (error reachability); §3.3, pp. 11–12 (Lemma 3 and Theorem 2(ii)); Appendix B, p. 22 (reduction using one FIFO channel and resets). The input representation is the convention of the linked problem.
- Proceedings edition of the same paper: *Static Analysis*, SAS 2018, LNCS 11002, Springer, [pp. 86–106](https://doi.org/10.1007/978-3-319-99725-4_8) (not read; unverified).
