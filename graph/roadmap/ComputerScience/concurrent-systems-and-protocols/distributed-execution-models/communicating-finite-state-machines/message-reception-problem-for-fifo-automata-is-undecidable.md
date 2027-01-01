# The message reception problem for FIFO automata is undecidable

Let $\mathcal{A}$ be a [FIFO automaton](fifo-automata.md) over a finite message alphabet $\Sigma$, with set of traces $\operatorname{Tr}(\mathcal{A})$. The automaton is good for reduction if its only stable trace is the empty trace $\varepsilon$.

The message reception problem takes as input a FIFO automaton $\mathcal{A}$ and a distinguished message $m\in\Sigma$, and asks whether there exists a trace $\tau$ such that $\tau\cdot ?m\in\operatorname{Tr}(\mathcal{A})$, where $?m$ is the action of receiving $m$. This problem is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), already for FIFO automata that are good for reduction.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [FIFO automata and their traces](fifo-automata.md)

## Proof depends on

- [The existence of an n-tiling with an initial and a final tile is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/existence-of-n-tilings-is-undecidable.md): an instance becomes a message reception instance for its final tile, through the FIFO automaton of the source's proof
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): the map from an instance to the FIFO automaton and its final tile is computable
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): a decider for message reception would give one for the n-tiling problem

## Sources

- Alain Finkel and Etienne Lozes, "Synchronizability of communicating finite state machines is not decidable", *Logical Methods in Computer Science* 19(4), article 33, 2023, <https://doi.org/10.46298/lmcs-19(4:33)2023>; arXiv:1702.07213v7, <https://arxiv.org/abs/1702.07213v7>, the journal version: Section 3.1, Definition 3.1 and Lemma 3.3 with its proof, pp. 33:7–33:8; Section 3.4, Definition 3.12 and the remark after it, p. 33:14.
