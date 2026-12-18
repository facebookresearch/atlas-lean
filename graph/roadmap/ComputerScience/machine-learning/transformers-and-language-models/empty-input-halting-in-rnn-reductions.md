# Empty-input halting in the recurrent network reductions

Given the finite transition table of a deterministic single-tape Turing machine $M$, with its start state and blank symbol specified, it is undecidable whether $M$ halts on the empty word. The machine is the input; the word on the tape is always empty.

## Depends on

- [Halting of a single-tape machine](../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

Supply the undecidability of this precise machine problem for the model used by the simulation. In particular, connect the machine encoding and empty input to the code or fixed machine and varying input in the linked undecidability theorems. Chen et al. use empty-input halting as the starting problem, not as a result proved by the network construction.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Theorem 4 and the reduction before Theorem 6, pp. 2265–2266; §§5–6, proofs of Theorems 12 and 13, p. 2269.
