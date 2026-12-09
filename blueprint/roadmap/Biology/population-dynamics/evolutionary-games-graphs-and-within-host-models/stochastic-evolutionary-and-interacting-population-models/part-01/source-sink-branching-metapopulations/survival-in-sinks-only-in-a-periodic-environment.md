# Survival in sinks only in a periodic environment

This page considers two patches whose mean offspring numbers alternate periodically between two environmental states. It asks whether dispersal between them can let the metapopulation persist when neither patch could sustain a population on its own.

**Model.** There are two patches, $1$ and $2$. An individual in patch $i$ has a random number $N_i$ of offspring with $\mathbb E[N_i\log^+N_i] < \infty$ (where $\log^+x = \max(\log x, 0)$). Each offspring independently lands in patch $j$ with probability $d_{ij}$, with $p = d_{12}$, $1-p = d_{11}$, $q = d_{21}$ and $1-q = d_{22}$. Assume the dispersal chain $D = (d_{ij})$ is irreducible and aperiodic, and exclude the degenerate case of exactly one offspring a.s. in patch $1$.

The environment alternates at each generation between two states $e_1, e_2$, and it affects reproduction but not dispersal. Conditional on the environment, individuals reproduce independently. The mean offspring numbers are $M_1, M_2$ in patch $1$ and $m_1, m_2$ in patch $2$, in environments $e_1, e_2$ respectively. A patch is a *sink in the absence of dispersal* if, without dispersal, the population in it would become extinct a.s. The metapopulation *persists* if it survives with positive probability.

**Proposition.** In this model both patches can be sinks in the absence of dispersal ($M_1M_2 \le 1$, $m_1m_2\le1$) while the dispersing metapopulation persists: with $p = q = \tfrac12$ and $m_1 = m_2 = m$ it suffices that $m(M_1 + M_2) > 4$.

## Sources

- Vincent Bansaye, Amaury Lambert, "Past, growth and persistence of source-sink metapopulations", arXiv (2011). The remark following Theorem 4.1. <https://doi.org/10.48550/arXiv.1111.2535>. Published version: "New approaches to source–sink metapopulations decoupling demography and dispersal", Theoretical Population Biology 88 (2013), 31–46, <https://doi.org/10.1016/j.tpb.2013.06.003>; the locator above refers to the arXiv version.
