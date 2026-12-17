# Lossy counter machines with simultaneous operations

A lossy counter machine has a finite set $Q$ of control states, $n\ge 1$ counters taking values in $\mathbb N=\{0,1,2,\ldots\}$, and a finite set of instructions. Each instruction specifies a source state, a destination state, and one operation for each counter: increment, decrement, skip, or zero test. The instruction permits a step from $(p,\mathbf x)$ to $(q,\mathbf y)$ if its source is $p$, its destination is $q$, and for every $1\le i\le n$ the corresponding condition holds: $y_i\le x_i+1$ for increment, $y_i\le x_i-1$ for decrement, $y_i\le x_i$ for skip, and $x_i=y_i=0$ for a zero test. A run is a finite sequence of configurations connected by these steps. The reachability set from a configuration consists of all endpoints of runs starting there, including the configuration itself by the run with no steps.

## Depends on

None.

## Proof depends on

None.

## Sources

- Wojciech Czerwiński and Łukasz Orlikowski, "Languages of Boundedly-Ambiguous Vector Addition Systems with States", CONCUR 2025, doi:10.4230/LIPIcs.CONCUR.2025.13, arXiv:2504.07669v2, Section 5, machine semantics and reachability, pp. 13:12–13:13.
