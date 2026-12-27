# Processor time equals working time plus idle time

Let $T$ be a finite nonempty task set executed on an integer number $m\ge 1$ of processors. Each task $u$ is assigned to one processor for the half-open interval $[s(u),s(u)+p(u))$, where $s(u)\ge 0$ and $p(u)\ge 0$. Intervals assigned to the same processor are disjoint. Let $C$ be the latest value of $s(u)+p(u)$, and let $I$ be the sum over processors of the lengths of the portions of $[0,C)$ not occupied by assigned tasks. The length of each such portion is the sum of its disjoint half-open interval lengths. Then

$$mC=\sum_{u\in T}p(u)+I.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, SIAM Journal on Applied Mathematics 17(2), March 1969 journal version, pp. 416–429, §3, proof of Theorem 1, p. 420, equality in (5).
