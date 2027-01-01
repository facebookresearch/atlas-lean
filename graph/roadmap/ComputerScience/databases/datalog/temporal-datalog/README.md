# Temporal datalog

DatalogMTL uses metric temporal operators to express rules about facts that
hold over intervals. The consistency problem below uses real time and allows
diamonds in rule heads. The stable model problem uses rational time and default
negation instead.

- [Time intervals and metric ranges in real-time datalogMTL](datalogmtl-time-intervals.md)
- [Propositional metric atoms of real-time datalogMTL](datalogmtl-propositional-atoms.md)
- [Truth of a propositional metric atom on the real line](datalogmtl-real-time-truth.md)
- [Inputs for propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-inputs.md)
- [Consistency of propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-consistency.md)
- [Two-counter configurations in real-time blocks](two-counter-configurations-in-time-blocks.md)
- [Diamond rules for two-counter instructions](diamond-rules-for-two-counter-instructions.md)
- [A machine step forces the next block](forced-counter-updates-between-blocks.md)
- [A real-time model for a non-halting run](model-for-an-infinite-counter-run.md)
- [Halting excludes every real-time model](halting-excludes-a-real-time-model.md)
- [Two-counter non-halting reduces to datalogMTL consistency with fixed data](fixed-data-reduction-to-datalogmtl-consistency.md)
- [Consistency of propositional datalogMTL with diamonds in rule heads is undecidable](datalogmtl-with-diamonds-in-heads-undecidable.md)
- [Stable model existence for DatalogMTL with negation over the rationals is undecidable](stable-models-of-datalogmtl-over-the-rationals.md)

For comparison, ordinary datalogMTL allows only boxes as temporal operators
in rule heads. Its consistency problem is EXPSPACE-complete when both the
program and data are input, with EXPSPACE-hardness already for nullary
predicates.

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), Section 2 and Theorem 8 (not read; unverified).
