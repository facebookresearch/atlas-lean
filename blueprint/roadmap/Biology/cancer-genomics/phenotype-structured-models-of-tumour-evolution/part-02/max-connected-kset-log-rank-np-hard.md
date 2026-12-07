# The max connected $k$-set log-rank problem is NP-hard on general graphs

**The max connected $k$-set log-rank problem is NP-hard on general graphs** (Altieri, Hansen
and Vandin, Section 2.1). Given $m$ patients sorted by survival time with censoring indicators
$c_j \in \{0, 1\}$, an $n \times m$ binary mutation matrix $M$ over genes $G$, an arbitrary
interaction graph $I$ on $G$, a size $k$ and a rational threshold $B$, the problem asks whether
some set $S \subseteq G$ of $k$ genes whose induced subgraph $I[S]$ is connected has score
$w(S) \ge B$, with $w(S) = 0$ when $m_1 = 0$ or $m_1 = m$. This decision problem, over the
canonical bitstring encoding of instances (`maxConnectedKSetLogRankDec`), is NP-hard
(`Cslib.Complexity.NPHard`). When $I$ is complete and $k \ge 1$ the problem is the max $k$-set
log-rank problem (`maxConnectedKSetLogRankDec_completeEdges`), which is NP-hard by Theorem 1.

## Sources

- F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, the remark after the definition of the max connected $k$-set log-rank problem.
