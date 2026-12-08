# The max connected $k$-set log-rank problem is NP-hard on graphs with a node of degree $O(n^{1/c})$

**The max connected $k$-set log-rank problem is NP-hard on graphs with a node of degree
$O(n^{1/c})$** (Altieri, Hansen and Vandin, Theorem 2). Given $m$ patients sorted by survival
time with censoring indicators $c_j \in \{0, 1\}$, an $n \times m$ binary mutation matrix $M$
over genes $G$, an interaction graph $I$ on $G$, a size $k$ and a rational threshold $B$, the max
connected $k$-set log-rank problem asks whether some set $S \subseteq G$ of $k$ genes whose
induced subgraph $I[S]$ is connected has score

$$w(S) = \frac{V(x^S, c)}{\sqrt{m_1 (m - m_1)}} \ge B,$$

with $x^S$, $m_1$ and the log-rank statistic $V$ as for the max $k$-set problem, and $w(S) = 0$
when $m_1 = 0$ or $m_1 = m$. Let $\gamma > 1$ (the source's constant $c$, renamed to keep it
apart from the censoring vector). Then there is a constant $C > 0$ such that the problem
restricted to instances whose interaction graph, on $n$ genes, has at least one vertex of degree
at most $C n^{1/\gamma}$ (`maxConnectedKSetLogRankVertexDegreeDec γ C`, which rejects every
other bitstring) is NP-hard (`Cslib.Complexity.NPHard`).

## Sources

- F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, Theorem 2.
