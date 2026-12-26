# Empty-input halting in the recurrent network reductions

Given the finite transition table of a deterministic single-tape Turing machine $M$, with its start state and blank symbol specified, it is undecidable whether $M$ halts on the empty word. The machine is the input; the word on the tape is always empty.

## Depends on

- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

Spell out the effective translation from a fixed machine and a variable input word to a machine started on the empty word. Compile the word into a finite sequence of states that writes it, restores the head to the original input position and enters the simulated start state. Include the empty word and verify preservation of halting. Relate the encodings in the linked undecidability theorems to the transition table used by the simulation. Chen et al. take empty-input halting as their starting problem.

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Theorem 4 and the reduction before Theorem 6, pp. 2265–2266; §§5–6, proofs of Theorems 12 and 13, p. 2269.
