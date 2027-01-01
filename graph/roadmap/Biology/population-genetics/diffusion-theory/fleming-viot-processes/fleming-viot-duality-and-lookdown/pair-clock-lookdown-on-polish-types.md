# The pair-clock lookdown system on a complete separable metric type space

Let $E$ be a nonempty complete separable metric space with its Borel sets. Fix a Borel time-homogeneous Markov family $(Q_x)_{x\in E}$ on $D_E[0,\infty)$, the space of right-continuous $E$-valued paths with left limits. Under $Q_x$ the coordinate process $Y$ starts at $x$ and satisfies $Q_x(Y(t)=Y(t-))=1$ for each deterministic $t>0$. Start with a sequence $(X_k(0))_{k\ge 1}$ whose law is invariant under permutations of finitely many indices. For each pair of positive integers $i<j$, take an independent rate-one Poisson clock $L_{ij}$, with the clocks independent of the initial sequence.

Define the pair-clock lookdown system $(X_k(t))_{k\ge 1,\ t\ge 0}$ inductively in $k$. For level $k$, use the rings of exactly those clocks $L_{ij}$ with $1\le i<j\le k$ as restart times. This finite family has locally finite ring times, almost surely with no coincidences. At a ring time $s$ of $L_{ij}$, the update across the levels is

$$
X_k(s)=\begin{cases}
X_k(s-),&1\le k<j,\\
X_i(s-),&k=j,\\
X_{k-1}(s-),&k>j,
\end{cases}
$$

where $X_r(s-)$ denotes the type immediately before the ring at level $r$. In particular, every update of level $k$ uses only pre-ring types at levels at most $k$. From time zero and after each restart, evolve level $k$ up to its next restart with the law $Q_x$, where $x$ is its initial or updated type. Conditional on the clocks and the history through the start of the interval, this segment has the Markov law from $x$ restricted to that interval. Use fresh randomness at each restart, independent across levels and intervals and independent of the initial sequence and clocks. Level $1$ has no restart times.

## Depends on

- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

None.

## Sources

- P. Donnelly and T. G. Kurtz, “Particle representations for measure-valued population models,” The Annals of Probability 27 (1999), 166–205, doi:10.1214/aop/1022677258, Sections 1.2–1.3, pp. 167–170; Section 3.3, pp. 179–182, especially equation (3.18) and the pair-event construction on p. 182; Section 6.2, p. 197 (constant-rate specialization).
