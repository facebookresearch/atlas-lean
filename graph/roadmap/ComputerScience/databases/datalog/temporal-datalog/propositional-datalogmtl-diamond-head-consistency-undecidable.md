# Undecidability of propositional datalogMTL consistency with diamond heads

Theorem 10 of Brandt et al. states that no algorithm [decides](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), given a [propositional datalogMTL program with diamonds allowed in rule heads](datalogmtl-diamond-head-programs.md) and a finite data instance, whether [the program and instance have a model](datalogmtl-consistency.md).

## Proof sketch in the source

The authors propose a reduction from [non-halting of a two-counter machine started with both counters zero](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md); Theorem 10 is recorded here as their stated result, pending a proof that establishes it. In the [four-unit block encoding](datalogmtl-two-counter-configuration-encoding.md), a punctual shift by four transfers markers to the next configuration. For an increment, the authors describe (8) as using a diamond in the head to choose a point marked $N$ after the last counter marker $C$, or somewhere in the counter interval when it is empty. Rules (9) copy $C$ and turn $N$ into $C$ in the next block; (10) transfers the background marker $Z$. With $P_n$ denoting the halt instruction, the final constraint is $\bot\leftarrow P_n$. The intended equivalence is consistency of the constructed pair if and only if the machine does not halt.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [DatalogMTL programs with diamonds in rule heads](datalogmtl-diamond-head-programs.md)
- [Consistency of a program and a data instance](datalogmtl-consistency.md)

## Proof depends on

- [Two-counter machine universality and the zero-start halting problem](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Encoding two-counter configurations in four-unit time blocks](datalogmtl-two-counter-configuration-encoding.md)

## Expansion

The proof obligation is the two directions of the reduction, not just the interpretation of the markers. In particular, a justification of the increment from an initially empty counter must account for the $Z$ facts in (6), the $Z,N$ constraint in (7), and the diamond witness required in (8).

## Sources

- S. Brandt, E. Güzel Kalaycı, V. Ryzhikov, G. Xiao and M. Zakharyaschev, [“Querying Log Data with Metric Temporal Logic”](https://doi.org/10.1613/jair.1.11229), *Journal of Artificial Intelligence Research* 62 (2018), §3, Theorem 10 and its proof, pp. 846–847, especially (6)–(10) and the concluding halt constraint. The same numbering is used in [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3).
