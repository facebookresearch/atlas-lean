# Bounded non-termination is undecidable for queue machines

No multi-stack Turing machine decides the following predicate on natural numbers. The number must code a queue machine $M$ and input word $x$ as in [Bounded non-termination of a queue machine](bounded-queue-runs.md), and the run of $M$ on $x$ must be infinite with a finite upper bound on its queue lengths. The bound is not supplied. Invalid codes are negative instances.

## Depends on

- [Bounded non-termination of a queue machine](bounded-queue-runs.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [The restricted machine evaluates like the original](../../../../TheoryOfComputation/turing-machines/single-tape/restricting-a-single-tape-machine-to-a-supportin/eval-restrict.md) (to work with the finite supporting set of states)
- [Queue-machine acceptance is undecidable](queue-machine-acceptance-undecidable.md) (acceptance there is reaching the empty queue, that is, termination)

## Expansion

The proof in Appendix C.1 of the source starts from the undecidability of termination, that is of reaching the empty queue, for queue machines on a given input, which is [Queue-machine acceptance is undecidable](queue-machine-acceptance-undecidable.md). Boundedness alone is then undecidable, because on a bounded run termination is decided by exploring the finitely many reachable configurations, and boundedness reduces to bounded non-termination by a fresh symbol that is put back whenever it is read. The source only sketches the starting step, in Section 4.1 (p. 31): a queue machine simulates a single-tape Turing machine by cycling its encoded configuration through the queue, with a reference to Kozen, *Automata and Computability* (Springer, 1997), p. 354, solution to Exercise 99 (not read; unverified). That page uses deterministic Turing machines as deciders and any effective description of the instances. A good expansion transfers it to multi-stack deciders and the instance codes used here, by that simulation from the halting problem linked above, and states the two reductions on pages linked under `## Proof depends on`.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, *On the Boundary between Decidability and Undecidability of Asynchronous Session Subtyping*, [author's accepted manuscript](https://cris.unibo.it/handle/11585/620965) and [arXiv:1703.00659v3](https://arxiv.org/pdf/1703.00659v3), Section 4.1 (termination prerequisite, p. 31), Lemma 4.4 (p. 34) and its proof in Appendix C.1 (pp. 74–75). Publisher edition: [*Theoretical Computer Science* 722 (2018), 19–51](https://doi.org/10.1016/j.tcs.2018.02.010) (not read; unverified).
