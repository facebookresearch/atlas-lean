# Safety over a finite horizon follows from the finite executions

Let $H$ be a closed-invariant [hybrid automaton](hybrid-automata-and-their-executions.md), let $S$ be a set of its states, and let $T \ge 0$. The duration of a finite execution is the sum of the durations of its dwells. Suppose that every finite execution of duration at most $T$ from a state in $\mathrm{Init}$ ends in $S$.

Then every state that an [infinite execution](infinite-and-zeno-executions.md) from a state in $\mathrm{Init}$ occupies at a time $t \le T$ belongs to $S$. In particular, if the execution makes only finitely many jumps at times in $[0, T']$ for every $T' \ge 0$, or if its jumps have a dwell time $\delta > 0$, then it occupies at least one state at every time $t \in [0, T]$, and all of them are in $S$.

For a Zeno execution with elapsed time $Z < T$ the first statement holds too, but the execution occupies no state at the times in $(Z, T]$, so nothing is said about them. For this reason a statement about the whole horizon $[0, T]$ is made for executions with finitely many jumps in bounded time, or under a dwell-time hypothesis.

## Depends on

- [Hybrid automata and their executions](hybrid-automata-and-their-executions.md), for finite executions
- [Infinite and Zeno executions of a hybrid automaton](infinite-and-zeno-executions.md)

## Proof depends on

- [An execution is not Zeno exactly if it jumps finitely often in bounded time](finitely-many-jumps-in-bounded-time.md)

## Expansion

A good expansion shows that a time step can be cut at any time of its duration, and that every state occupied by an infinite execution is therefore the end of a finite execution.

## Sources

- ATLAS, [Hybrid automata and their executions](hybrid-automata-and-their-executions.md), for the definitions only. The main result is derived here.
