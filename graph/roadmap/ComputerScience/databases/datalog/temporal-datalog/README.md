# Temporal datalog

Datalog extended with metric temporal operators over dense time, and the complexity of its reasoning problems.

The head grammar matters. In ordinary datalogMTL, consistency checking is [EXPSPACE](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/expspace.md)-complete in combined complexity, and the lower bound already holds for propositional programs. This language admits punctual ranges; the corresponding satisfiability problem for full propositional metric temporal logic with punctual ranges is undecidable (Alur and Henzinger). For the extension allowing diamonds in rule heads, Brandt et al. state the undecidability result below. Their proof credits Madnani, Krishna and Pandya for ideas from a non-Horn fragment of metric temporal logic.

- [Intervals and ranges in datalogMTL](datalogmtl-intervals-and-ranges.md)
- [Metric atoms of datalogMTL](datalogmtl-metric-atoms.md)
- [DatalogMTL programs with diamonds in rule heads](datalogmtl-diamond-head-programs.md)
- [Consistency of a datalogMTL program and a data instance](datalogmtl-consistency.md)
- [Encoding two-counter configurations in four-unit time blocks](datalogmtl-two-counter-configuration-encoding.md)
- [Undecidability of propositional datalogMTL consistency with diamond heads](propositional-datalogmtl-diamond-head-consistency-undecidable.md)
- [Stable model existence for DatalogMTL with negation over the rationals is undecidable](stable-models-of-datalogmtl-over-the-rationals.md)

## Sources

- S. Brandt, E. Güzel Kalaycı, V. Ryzhikov, G. Xiao and M. Zakharyaschev, [“Querying Log Data with Metric Temporal Logic”](https://doi.org/10.1613/jair.1.11229), *Journal of Artificial Intelligence Research* 62 (2018), pp. 829–877. See §2 (language and models); §3, Theorem 8, pp. 843–845 (ordinary datalogMTL), the paragraph following its proof on p. 845 (Alur and Henzinger's comparison), and Theorem 10, pp. 846–847 (diamond heads and the proof's attribution). See also [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3).
