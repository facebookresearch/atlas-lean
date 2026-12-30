# Inputs for propositional datalogMTL with diamonds in rule heads

An input to the consistency problem for propositional datalogMTL$^\Diamond$
is a pair $(\Pi,\mathcal D)$ over nullary predicates. Both components are
finite and either may be empty.

The program $\Pi$ is a set of rules

$$
H\leftarrow B_1\wedge\cdots\wedge B_k,\qquad k\ge 1.
$$

Each $B_i$ is a [propositional metric atom](datalogmtl-propositional-atoms.md)
or an inequality $u\ne v$ of [terms](../../conjunctive-queries-and-join-processing/conjunctive-queries/term.md)
(variables or constants). The head $H$ is either $\bot$ or a metric atom built
from a predicate or $\top$ by applying zero or more boxes or diamonds in either
time direction. Neither until nor since may occur anywhere in the head.

The data instance $\mathcal D$ is a set of facts $P@J$, where $P$ is a
predicate and $J$ is a [time interval](datalogmtl-time-intervals.md). Unlike
an operator range, $J$ can contain negative times. The finite endpoints in
both rules and data are written in binary.

## Depends on

- [Propositional metric atoms of real-time datalogMTL](datalogmtl-propositional-atoms.md)
- [Time intervals and metric ranges in real-time datalogMTL](datalogmtl-time-intervals.md)
- [Terms with variables and constants](../../conjunctive-queries-and-join-processing/conjunctive-queries/term.md)

## Proof depends on

None.

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), Section 2 and Theorem 10 (not read; unverified).
