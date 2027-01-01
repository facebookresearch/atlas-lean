# Active sets change only at event times

Let $I$ be a finite set of activities with real start times $S_i$ and durations $p_i\ge0$, let $A_t=\{i\in I:S_i\le t<S_i+p_i\}$ be the [active set](active-set-and-renewable-resource-load.md) at the real time $t$, and let $E$ be the finite set of the event times, that is, of all numbers $S_i$ and $S_i+p_i$ with $i\in I$. Let $t\in\mathbb R$.

1. If some event time is at most $t$, and $e$ is the greatest such event time, then $A_t=A_e$.
2. If no event time is at most $t$, then $A_t=\emptyset$.
3. If every event time is at most $t$, then $A_t=\emptyset$.

So for two consecutive event times $e<e'$ the active set is $A_e$ on the whole interval $[e,e')$. It is empty before the first event time, and at and after the last one. The same holds for the load of every resource, with the value $0$ for an empty active set. Several starts and completions may happen at the same time, durations may be $0$, and $I$ may be empty; in the last case $E$ is empty, and items 2 and 3 both apply.

## Depends on

- [Active set and renewable resource load](active-set-and-renewable-resource-load.md)

## Proof depends on

- Every nonempty finite set of real numbers has a greatest element, for the event time $e$ in item 1.

## Expansion

The statement and its proof are derived here. It remains to look for a place in a textbook on scheduling that states it for real times.

## Sources

- The statement and its proof are derived here.
