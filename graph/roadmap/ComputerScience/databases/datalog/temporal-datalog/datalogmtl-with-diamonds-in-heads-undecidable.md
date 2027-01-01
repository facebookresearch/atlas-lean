# Consistency of propositional datalogMTL with diamonds in rule heads is undecidable

No algorithm decides, given a [propositional datalogMTL$^\Diamond$ program and a data instance](datalogmtl-diamond-inputs.md)
$(\Pi,\mathcal D)$, whether they are [consistent](datalogmtl-diamond-consistency.md).
That is, no [multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
decides on finite descriptions of these pairs whether a single interpretation
on $\mathbb R$ satisfies all the rules at every time under every assignment
and all the facts throughout their intervals.

Both the program and the data are input. All predicates are nullary, finite
interval endpoints are dyadic rationals written in binary, and the heads may
use future and past diamonds as well as boxes.

## Depends on

- [Inputs for propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-inputs.md)
- [Consistency of propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-consistency.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Two-counter non-halting reduces to datalogMTL consistency with fixed data](fixed-data-reduction-to-datalogmtl-consistency.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), Theorem 10 (not read; unverified).
