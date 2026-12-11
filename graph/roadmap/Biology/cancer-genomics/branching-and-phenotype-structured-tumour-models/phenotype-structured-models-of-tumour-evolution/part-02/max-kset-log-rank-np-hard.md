# The max $k$-set log-rank problem is NP-hard

**The max $k$-set log-rank problem is NP-hard** (Altieri, Hansen and Vandin, Theorem 1).
Given $m$ patients sorted by survival time with censoring indicators $c_j \in \{0, 1\}$, an
$n \times m$ binary mutation matrix $M$ over genes $G$, a size $k$ and a rational threshold $B$,
the problem asks whether some set $S \subseteq G$ of $k$ genes has score

$$w(S) = \frac{V(x^S, c)}{\sqrt{m_1 (m - m_1)}} \ge B,$$

where $x^S_j = 1$ when some gene of $S$ is mutated in patient $j$, $m_1 = \sum_j x^S_j$, $V$ is the
log-rank statistic of Eq. (1), and $w(S) = 0$ when $m_1 = 0$ or $m_1 = m$. This decision problem,
over the canonical bitstring encoding of instances (`maxKSetLogRankDec`), is NP-hard
(`Cslib.Complexity.NPHard`): every decision problem in NP has a polynomial-time many-one
reduction to it.

## Sources

- F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10 (2019) 265 (PMC6468148), Section 2.1, Theorem 1.
