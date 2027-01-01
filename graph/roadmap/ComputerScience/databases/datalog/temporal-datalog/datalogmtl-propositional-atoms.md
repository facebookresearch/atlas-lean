# Propositional metric atoms of real-time datalogMTL

A propositional metric atom is a finite expression built by the following
rules. Write $P$ for a nullary predicate, using natural numbers as predicate
names. Each occurrence of $I$ denotes a [metric range](datalogmtl-time-intervals.md).

- $P$ and the truth constant $\top$ are atoms.
- For an atom $A$, the future and past boxes $\Box_{+,I} A$, $\Box_{-,I} A$ and
  the future and past diamonds $\Diamond_{+,I} A$, $\Diamond_{-,I} A$ are atoms.
- For atoms $A$ and $B$, so are $A\,\mathcal U_I\,B$ (until) and
  $A\,\mathcal S_I\,B$ (since).

These rules allow nesting. Falsity $\bot$ is a separate rule head, not an
additional constructor of metric atoms.

## Depends on

- [Time intervals and metric ranges in real-time datalogMTL](datalogmtl-time-intervals.md)

## Proof depends on

None.

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), Section 2 (not read; unverified).
