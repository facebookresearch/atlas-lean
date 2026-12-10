# Source–sink persistence via the depleting rate

This page considers a metapopulation with one source patch and sinks that all share a single quality. It asks when such a metapopulation survives with positive probability. The answer is expressed through the source's growth, its dispersal probability and the time a random disperser spends in sinks.

**Model.** Patches $1,\dots,K$ form a weighted directed graph. An individual in patch $i$ has a random number $N_i$ of offspring with mean $m_i$ and $\mathbb E[N_i\log^+N_i] < \infty$ (where $\log^+x = \max(\log x, 0)$). Each offspring independently lands in patch $j$ with probability $d_{ij}$. The numbers $Z^{(i)}_n$ of individuals in patch $i$ at generation $n$ form a multitype Galton–Watson process. Assume the dispersal chain $D = (d_{ij})$ is irreducible and aperiodic, and exclude the degenerate case of exactly one offspring a.s. in patch $1$. Let $(X_n)$ be the **random disperser**, the Markov chain with transition matrix $D$, started at $X_0 = 1$.

**One source type, one sink type.** Let $M := m_1 > 1 > m := m_2 = \cdots = m_K$. Let $p = \sum_{j\ge2}d_{1j}$ be the dispersal probability from the source, and let $\sigma = \inf\{n\ge0 : X_n \ne 1\}$ be the disperser's first visit to a sink. Then $S = \inf\{n\ge0 : X_{\sigma+n} = 1\}$ is the time the disperser spends in sinks between two consecutive visits to sources.

**Proposition.** Survival of the metapopulation has positive probability if and only if

$$M(1-p) + e\,Mp > 1, \qquad e := \mathbb E[m^S] = \sum_{k\ge1}m^k\,\mathbb P(S = k),$$

where $e$ is the *depleting rate* of the sink habitat.

## Expansion

The criterion splits the excursion from the source into two cases. Either the disperser stays put (probability $1-p$, factor $M$), or it leaves and spends $S$ generations in sinks (factor $Mp\,m^S$).

## Sources

- Vincent Bansaye, Amaury Lambert, "Past, growth and persistence of source-sink metapopulations", arXiv (2011). Proposition 2.2. <https://doi.org/10.48550/arXiv.1111.2535>. Published version: "New approaches to source–sink metapopulations decoupling demography and dispersal", Theoretical Population Biology 88 (2013), 31–46, <https://doi.org/10.1016/j.tpb.2013.06.003>; the locator above refers to the arXiv version.
