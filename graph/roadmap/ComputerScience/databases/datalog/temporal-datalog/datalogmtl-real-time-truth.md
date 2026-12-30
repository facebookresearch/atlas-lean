# Truth of a propositional metric atom on the real line

An interpretation $V$ assigns to each nullary predicate $P$ a set $V(P)$ of
real times. For a [metric range](datalogmtl-time-intervals.md) $I$ and a time
$t\in\mathbb R$, the future and past windows are respectively

$$
W_+(t,I)=\{s\in\mathbb R:s-t\in I\},\qquad
W_-(t,I)=\{s\in\mathbb R:t-s\in I\}.
$$

Truth of a [propositional metric atom](datalogmtl-propositional-atoms.md) at
$t$ in $V$ is defined recursively:

- $P$ holds exactly when $t\in V(P)$, and $\top$ always holds.
- For $d\in\{+,-\}$, $\Box_{d,I} A$ requires $A$ at every point of $W_d(t,I)$,
  whereas $\Diamond_{d,I} A$ requires $A$ at some point of that window.
- $A\,\mathcal U_I\,B$ holds exactly when some $s\in W_+(t,I)$ satisfies $B$
  and $A$ holds throughout $(t,s)$.
- $A\,\mathcal S_I\,B$ holds exactly when some $s\in W_-(t,I)$ satisfies $B$
  and $A$ holds throughout $(s,t)$.

As in the [rational-time convention](../holds.md), only strictly intermediate
points are tested for $A$ in the last two clauses. A witness $s=t$ is allowed
if $0\in I$, in which case the test for $A$ is vacuous. Here all the time
quantifiers range over real numbers, not just dyadic endpoints or fact times.

## Depends on

- [Propositional metric atoms of real-time datalogMTL](datalogmtl-propositional-atoms.md)
- [Time intervals and metric ranges in real-time datalogMTL](datalogmtl-time-intervals.md)

## Proof depends on

None.

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), Section 2 (not read; unverified).
