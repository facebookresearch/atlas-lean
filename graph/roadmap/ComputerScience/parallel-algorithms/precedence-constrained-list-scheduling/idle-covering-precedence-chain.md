# A precedence chain covers every idle time

Let $T$ be a finite nonempty task set with a strict partial order $\prec$ and positive real processing times $p(u)$ for $u\in T$. Use the fixed-priority greedy rule on an integer number $m\ge 1$ of identical processors and a fixed ordering of all tasks. At time zero and after all completions at each subsequent completion time, repeatedly assign the first unstarted task whose predecessors have finished to the lowest-index free processor, stopping when no such assignment is possible. A task $u$ started at $s(u)$ occupies its assigned processor without interruption on $[s(u),s(u)+p(u))$. Let $C$ be the latest task finishing time. There are distinct tasks $u_1\prec\cdots\prec u_k$, with $1\le k\le |T|$, such that at every $t\in[0,C)$ at which any processor is idle, some $u_i$ is executing.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, SIAM Journal on Applied Mathematics 17(2), March 1969 journal version, pp. 416–429, §2, p. 416, and §3, proof of Theorem 1, pp. 419–420, chain construction before inequality (2).
