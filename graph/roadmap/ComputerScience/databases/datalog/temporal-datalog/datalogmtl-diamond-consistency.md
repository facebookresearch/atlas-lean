# Consistency of propositional datalogMTL with diamonds in rule heads

A [program and data instance](datalogmtl-diamond-inputs.md) $(\Pi,\mathcal D)$
are *consistent* if there is a single interpretation $V$ assigning each
predicate a set of real times and satisfying both conditions below.

- For every $P@J\in\mathcal D$, one has $J\subseteq V(P)$.
- For every rule $H\leftarrow B_1\wedge\cdots\wedge B_k$ of $\Pi$, every real
  time $t$ and every assignment of domain values to the variables, if all
  $B_i$ hold at $t$ then $H$ holds at $t$.

Use [metric truth on the real line](datalogmtl-real-time-truth.md) for the
atoms. For an inequality $u\ne v$, the two [term values](../../conjunctive-queries-and-join-processing/conjunctive-queries/eval.md)
under the assignment must differ; variables range over the natural numbers
and constants denote themselves. The head $\bot$ is always false, so a rule
with this head forbids its body from holding at any time under any assignment.
An empty set of facts or rules places no condition on $V$ in the corresponding
clause.

## Depends on

- [Inputs for propositional datalogMTL with diamonds in rule heads](datalogmtl-diamond-inputs.md)
- [Truth of a propositional metric atom on the real line](datalogmtl-real-time-truth.md)
- [Evaluation of terms](../../conjunctive-queries-and-join-processing/conjunctive-queries/eval.md)

## Proof depends on

None.

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), Section 2 and Theorem 10 (not read; unverified).
