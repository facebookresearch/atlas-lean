# History-based alternating bisimulation

Fix two iCGS $G,G'$ over the same players $I$ and atoms $P$, and a coalition $A\subseteq I$. A relation $R\subseteq H_G\times H_{G'}$ is a simulation for $A$ from $G$ to $G'$ exactly when there exists a strategy simulator $F$ in that direction such that every pair $h\mathrel{R} h'$ satisfies all three conditions:

1. The labels agree: $\pi(\operatorname{last}(h))=\pi'(\operatorname{last}(h'))$.
2. For each $i\in A$ and $k'\in H_{G'}$ with $h'\sim'_i k'$, some $k\in H_G$ satisfies $h\sim_i k$ and $k\mathrel{R} k'$.
3. Put $Q=C_A^G(h)$ and $Q'=C_A^{G'}(h')$. For every $k\in Q$ and $k'\in Q'$ with $k\mathrel{R} k'$, every $\sigma\in\operatorname{PStr}^G_A(Q)$ and every $l'\in\operatorname{succ}_{G'}(k',F_{h,h'}(\sigma))$, there is an $l\in\operatorname{succ}_G(k,\sigma)$ with $l\mathrel{R} l'$.

An $A$-bisimulation is a relation $R$ for which both $R$ and $R^{-1}$ are simulations for $A$ in their respective directions. Each direction has its own simulator. The games are $A$-bisimilar if such a relation contains the pair of one-state histories $(s_0,s'_0)$.

For $A=\varnothing$ both neighbourhoods are empty, so conditions 2 and 3 hold vacuously. Then every relation whose pairs satisfy condition 1 is an $\varnothing$-bisimulation, and $G,G'$ are $\varnothing$-bisimilar exactly when $\pi(s_0)=\pi'(s'_0)$.

## Depends on

- [Concurrent games with imperfect information and protocols](imperfect-information-concurrent-games.md)
- [Common knowledge on histories with perfect recall](common-knowledge-of-histories.md)
- [Partial coalition strategies and their successors](partial-coalition-strategies.md)
- [Strategy simulators for a coalition](coalition-strategy-simulators.md)

## Proof depends on

None.

## Sources

- F. Belardinelli, C. Dima, V. Malvone and F. Tiplea, *A Hennessy-Milner Theorem for ATL with Imperfect Information*, Proceedings of the 35th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2020), pp. 181–194, [doi:10.1145/3373718.3394784](https://doi.org/10.1145/3373718.3394784) (not read; unverified).
- Locators from [arXiv:2006.15000v1](https://arxiv.org/pdf/2006.15000v1) (2020), which was read: §3, Definitions 5–6 (simulators, simulation and bisimulation), PDF p. 8; §4, pointed structures before Theorem 2, PDF p. 12, and §5, Theorem 3, PDF p. 15 (initial histories).
