# Halting is undecidable for register programs with conditional decrement

No algorithm decides, given a register program $P$ with conditional decrement and an initial vector $\vec a \in \mathbb N^m$ for its $m$ registers, whether execution from instruction $1$ reaches the halt instruction. The register count and the length of the program are not fixed.

## Depends on

- [Register programs with conditional decrement](register-programs-with-conditional-decrement.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Output of a counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-eval.md), for the domain predicate in `Cslib.Decidability.exists_not_tm2Decidable_dom_counterEval`: for some fixed counter program, it is undecidable whether the output on the single input $x\in\mathbb N$ is defined.
- [Initial state of a counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-init.md)
- [One step of a counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-step.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The missing step is a computable translation of the fixed counter program and its input into this instruction set, preserving and reflecting halting. A simulation by finite instruction blocks must handle saturating decrement, restore the tested register on the nonzero branch of a zero test, and send every exit at or beyond the end of the counter program to the single halt position.

## Sources

- M. Bezem and J. Springintveld, [*A simple proof of the undecidability of inhabitation in λP*](https://doi.org/10.1017/S0956796800001969), *Journal of Functional Programming* 6(5), 1996, p. 758, opening paragraph (computational power and undecidability of halting) and Definition 1 (instruction set and inputs).
- ATLAS, [`Cslib.Decidability.exists_not_tm2Decidable_dom_counterEval`](https://github.com/facebookresearch/atlas-lean/blob/8c12b0b23765d56163a0d5ce303f126731efcdc9/library/CSLibExt/TheoryOfComputation/CounterMachineHalting.lean#L210) (fixed counter program only), with [`counterStep`, `counterInit` and `counterEval`](https://github.com/facebookresearch/atlas-lean/blob/8c12b0b23765d56163a0d5ce303f126731efcdc9/library/CSLibExt/Computability/Decidability/CounterMachines.lean#L83-L121) (source machine semantics). These use separate decrement and zero-test instructions.
