# An idle-covering chain bounds total idle time

Let $T$ be a finite nonempty task set with a strict partial order $\prec$, scheduled on an integer number $m\ge 1$ of processors. Each task $u$ occupies one processor on a half-open interval $[s(u),s(u)+p(u))$, with $s(u)\ge 0$ and $p(u)\ge 0$; intervals on the same processor are disjoint, and each predecessor finishes no later than its successor starts. Let $C$ be the latest finishing time and let $I$ be the sum over processors of the lengths of their unoccupied subsets of $[0,C)$, measured by summing disjoint interval lengths. Take a chain $u_1\prec\cdots\prec u_k$ of distinct tasks, with $1\le k\le |T|$, satisfying the idle-coverage condition: whenever a processor is unoccupied at a time in $[0,C)$, a chain task is executing. Then

$$I\le (m-1)\sum_{i=1}^{k}p(u_i).$$

## Depends on

None.

## Proof depends on

None.

## Sources

- R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, SIAM Journal on Applied Mathematics 17(2), March 1969 journal version, pp. 416–429, §3, proof of Theorem 1, p. 420, inequality (2).
