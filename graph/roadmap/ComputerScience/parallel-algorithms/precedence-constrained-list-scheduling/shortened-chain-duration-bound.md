# A shortened chain fits within the original finishing time

Let $T$ be a finite nonempty task set with strict partial orders $\prec$ and $\prec'$ such that $\prec'\subseteq\prec$ as sets of ordered pairs. Let $p,p':T\to[0,\infty)$ satisfy $p'(u)\le p(u)$ for every $u\in T$. In the original execution, each task $u$ runs without interruption from a nonnegative start time for $p(u)$ time units, and $u\prec v$ requires $u$ to finish no later than $v$ starts. Write $C$ for the latest finishing time of this execution. For any distinct tasks $u_1\prec'\cdots\prec' u_k$ with $1\le k\le |T|$,

$$\sum_{i=1}^{k}p'(u_i)\le\sum_{i=1}^{k}p(u_i)\le C.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- R. L. Graham, “Bounds on Multiprocessing Timing Anomalies”, SIAM Journal on Applied Mathematics 17(2), March 1969 journal version, pp. 416–429, §3, proof of Theorem 1, p. 420, inequalities (3)–(4).
