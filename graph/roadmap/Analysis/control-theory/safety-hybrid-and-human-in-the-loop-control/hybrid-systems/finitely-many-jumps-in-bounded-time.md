# An execution is not Zeno exactly if it jumps finitely often in bounded time

For an [infinite execution](infinite-and-zeno-executions.md) of a hybrid automaton with dwell durations $d_0, d_1, \dots$ the following are equivalent:

1. the execution is not Zeno;
2. for every $T \ge 0$ it makes only finitely many jumps at times in $[0, T]$;
3. it occupies a state at every time $t \ge 0$.

Let $\delta > 0$ and suppose that every two consecutive jumps are at least $\delta$ apart, that is, $d_i \ge \delta$ for all $i \ge 1$. Then these conditions hold, and for every $T \ge 0$ the number of jumps at times in $[0, T]$, including a jump at time $0$, is at most

$$
\lfloor T / \delta \rfloor + 1 .
$$

Equality holds for every $T$ if $d_0 = 0$ and $d_i = \delta$ for all $i \ge 1$.

## Depends on

- [Infinite and Zeno executions of a hybrid automaton](infinite-and-zeno-executions.md)

## Proof depends on

- [A dwell-time bound rules out Zeno executions](executions-with-half-open-domains/a-dwell-time-bound-rules-out-zeno-executions.md): its argument uses only the time intervals of the dwells, here $[t_i, t_{i+1}]$ with $t_0 = 0$

## Expansion

A good expansion proves the equivalence from the sequence of the jump times alone, and restates the bound for the number of jumps for this sequence.

## Sources

- ATLAS, [A dwell-time bound rules out Zeno executions](executions-with-half-open-domains/a-dwell-time-bound-rules-out-zeno-executions.md), for the bound under a dwell time. The equivalence is derived here.
