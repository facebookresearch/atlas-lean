# Empty-input halting in the recurrent network reductions

Given the finite transition table of a deterministic single-tape Turing machine $M$, with its start state and blank symbol specified, it is undecidable whether $M$ halts on the empty word. The machine is the input; the word on the tape is always empty.

Here a table is a [code for a single-tape machine](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/code.md): states and tape symbols are natural numbers, the start state is $0$, the blank is $0$, and a pair of a state and a symbol without an entry halts the machine. Undecidable means that the set of codes whose [machine](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md) [halts](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md) on the empty word is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), where codes are encoded through their tables.

## Depends on

- [Codes for single-tape machines](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/code.md)
- [Single-tape codes as tables](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/equiv-table.md): the encoding of codes.
- [The machine of a single-tape code](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/machine.md)
- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md): one fixed machine, with the word as the input.
- [Universality of codes](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/exists-code.md): a code for that machine.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Yining Chen, Sorcha Gilroy, Andreas Maletti, Jonathan May and Kevin Knight, [*Recurrent Neural Networks as Weighted Language Recognizers*](https://aclanthology.org/N18-1205.pdf), NAACL-HLT 2018, vol. 1, §3, Theorem 4 and the reduction before Theorem 6, pp. 2265–2266; §§5–6, proofs of Theorems 12 and 13, p. 2269.
