# Random-disperser criterion for persistence of source–sink metapopulations

**Model.** Patches $1,\dots,K$ form a weighted directed graph, with $K\ge1$. Start from one individual in patch $1$. Individuals reproduce independently: an individual in patch $i$ has a random number $N_i$ of offspring with mean $m_i$ and $\mathbb E[N_i\log^+N_i] < \infty$, and each offspring independently lands in patch $j$ with probability $d_{ij}$. The numbers $Z^{(i)}_n$ of individuals in each patch form a multitype Galton–Watson process with mean matrix $A = (m_id_{ij})$. Assume the dispersal chain $D = (d_{ij})$ is irreducible and aperiodic and, separately, that $A$ is primitive (equivalently, given this $D$, every $m_i>0$). Exclude the case of exactly one offspring almost surely in patch $1$. Let $(X_n)$ be the **random disperser**, the Markov chain with transition matrix $D$, started at $X_0 = 1$, and $T = \min\{n\ge1 : X_n = 1\}$ its return time to patch $1$.

**Theorem.**

1. (Persistence.) The metapopulation survives with positive probability if and only if

    $$m_1\,\mathbb E\Big[\prod_{i=1}^{T-1}m_{X_i}\Big] > 1.$$

    The expectation may be infinite. The empty product is one. On the null event of no return, set the product to one and the duration away from patch $1$ to zero.

2. (One source type, one sink type.) Suppose $K\ge2$ and $M := m_1 > 1 > m := m_2 = \cdots = m_K$. Write $p = \sum_{j\ge2}d_{1j}$ for the probability of leaving the source. Conditional on leaving ($X_1\ne 1$), the disperser spends $S=T-1\ge1$ generations in sinks before returning. The *depleting rate* of the sink habitat is

    $$e := \mathbb E[m^S\mid X_1\ne1] = \sum_{k\ge1}m^k\,\mathbb P(S = k\mid X_1\ne1).$$

    Survival has positive probability if and only if $M(1-p)+eMp>1$.

3. (Two patches, period-two environment.) Set $p=d_{12}$, $q=d_{21}$. Parents in even generations reproduce in environment $e_1$ and those in odd generations in $e_2$, with respective offspring means $(M_1,m_1)$ and $(M_2,m_2)$ in patches $1$ and $2$. The moment and primitivity assumptions apply in each environment, with the same $D$; the offspring count in patch $1$ is not almost surely one in at least one environment. The population persists with positive probability (non-extinction at all even generations) if and only if

    $$M_1M_2(1-p)^2 + (M_1m_2 + m_1M_2)\,pq + m_1m_2(1-q)^2 > \min\big(2,\ 1 + M_1M_2m_1m_2(1-p-q)^2\big).$$

    In particular both patches can be sinks in the absence of dispersal ($M_1M_2 \le 1$, $m_1m_2\le1$) while the dispersing metapopulation persists: with $p = q = \tfrac12$ and $m_1 = m_2 = m$ it suffices that $m(M_1 + M_2) > 4$.

## Sources

- Vincent Bansaye, Amaury Lambert, "Past, growth and persistence of source-sink metapopulations", arXiv (2011). Section 1 (model and random disperser), Theorem 2.1, Proposition 2.2, Theorem 4.1 and the remark following it. <https://doi.org/10.48550/arXiv.1111.2535>. Published version: "New approaches to source–sink metapopulations decoupling demography and dispersal", Theoretical Population Biology 88 (2013), 31–46, <https://doi.org/10.1016/j.tpb.2013.06.003>; locators above refer to the arXiv version.
