# On two disjoint cliques a single mutant never fixes

For $m \ge 2$, let $G$ be the graph on $N = 2m$ vertices that consists of two disjoint copies of the complete graph $K_m$, with weight $1$ on every edge and no self-loops.

**Theorem.** Every vertex of $G$ has positive total weight and [temperature](temperature-of-a-vertex.md) $1$, so $G$ is isothermal. But $G$ is not strongly connected: no path in $G$ leads from the first copy to the second. In the birth–death Moran process on $G$, for every $r > 0$, a single mutant of fitness $r$ placed at any vertex fixes with probability $0$. So the fixation probabilities under [uniform](fixation-probability-under-uniform-initialization.md) and [temperature initialization](fixation-probability-under-temperature-initialization.md) are

$$\rho(G, r, \mathrm U) = \rho(G, r, \mathrm T) = 0 .$$

So strong connectivity is needed in the theorem on [strongly connected isothermal graphs](strongly-connected-isothermal-graphs-are-not-amplifiers.md).

## Sources

- A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary graph theory", Communications Biology 1 (2018), article 71, Introduction and Methods ("Model", "Initialization scheme", Eqs. (1)–(2), "Amplifiers"), <https://doi.org/10.1038/s42003-018-0078-7>, PMCID PMC6123726.
- J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Fast and strong amplifiers of natural selection", Nature Communications 12 (2021), article 4009, Results ("Model", "Amplifiers and strong amplifiers", Eqs. (1)–(2)), <https://doi.org/10.1038/s41467-021-24271-w>, PMCID PMC8242091.
- The sources work with connected graphs throughout; the example is derived here.
