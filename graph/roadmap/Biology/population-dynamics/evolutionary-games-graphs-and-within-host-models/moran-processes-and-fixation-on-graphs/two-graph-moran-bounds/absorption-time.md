# Expected absorption time of the two-graph Moran process

For real matrices $W_R$ and $W_M$
on a finite vertex set $V$, a real $r$ and a set $S$ of vertices, the sum over $t \ge 0$ of
$\sum_T P^t(S, T)$ over the sets $T$ other than $\emptyset$ and $V$, where $P$ is
`transitionMatrix WR WM r`; the sum is read as $0$ unless the series converges absolutely. When
$W_R$ and $W_M$ are row-stochastic, $r > 0$ and $V$ is nonempty, $P$ is a stochastic matrix under
which $\emptyset$ and $V$ are absorbing, the term of index $t$ is the probability $P(\tau > t)$
that the process started from $S$ has not reached $\emptyset$ or $V$ by step $t$, and the sum,
when the series converges, is the expected value of the absorption time $\tau$.

## Sources

- introduced here, for the absorption time $\tau$ of T. Melissourgos, S. E. Nikoletseas, C. L. Raptopoulos and P. G. Spirakis, "An extension of the Moran process using type-specific connection graphs", J. Comput. System Sci. 124 (2022) 77–96, numbering of arXiv:1710.07365v3 (the version read), Section 7, which is stated there for the row-stochastic weight matrices of strongly connected directed graphs and $r > 0$.
