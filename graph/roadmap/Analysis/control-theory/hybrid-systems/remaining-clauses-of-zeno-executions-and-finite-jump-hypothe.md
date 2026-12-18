# Zeno executions and finite-jump hypotheses

An execution of a hybrid automaton is Zeno if it has infinitely many discrete transitions in finite time.
The positive-dwell case (with a positive minimum dwell time, the elapsed time tends to infinity and only finitely
many events occur in any bounded time interval) is a separate result and is not part of this node. This node
collects the remaining clauses.

## Expansion

1. Give the finite-horizon jump-count bound: if consecutive jumps are separated by at least $\tau_D>0$, then for every real $T\ge 0$ there are at most $\lfloor T/\tau_D\rfloor+1$ jumps in $[0,T]$, counting a jump at time $0$ if present.
2. State the quantification for safety over $[0,T]$: quantify over executions with finitely many jumps in that interval, or impose a positive dwell-time hypothesis ensuring that finiteness.

## Depends on


- [Hybrid automata and their executions](hybrid-automata-and-their-executions.md)
- [Zeno execution](executions-with-half-open-domains/zeno-execution.md)

## Proof depends on

- [A dwell-time bound rules out Zeno executions](executions-with-half-open-domains/a-dwell-time-bound-rules-out-zeno-executions.md)

## Sources

- J. Zhang, K. H. Johansson, J. Lygeros and S. Sastry, *Zeno hybrid systems*, International Journal of
  Robust and Nonlinear Control 11 (2001), abstract and introduction: Zeno executions as executions with
  infinitely many discrete transitions in finite time.
  <https://people.eecs.berkeley.edu/~sastry/pubs/OldSastryALL/ZhangZenoHybridSystems2001.pdf>
