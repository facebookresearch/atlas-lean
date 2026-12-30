# Fixation probability on the complete graph under both initializations

Let $K_N$ be the complete graph on $N$ vertices, with weight $1$ on every edge and no self-loops. Let $r > 0$ with $r \ne 1$.

**Theorem.** Let $N \ge 2$. Every vertex of $K_N$ has [temperature](temperature-of-a-vertex.md) $1$. In the birth–death Moran process on $K_N$, a single mutant of fitness $r$ fixes with the same probability from every vertex, the [Moran fixation probability](../../../../isothermal-theorem-for-evolutionary-graph-dynami/moran-fixation.md). So the fixation probabilities under [uniform](fixation-probability-under-uniform-initialization.md) and [temperature initialization](fixation-probability-under-temperature-initialization.md) are

$$\rho(K_N, r, \mathrm U) = \rho(K_N, r, \mathrm T) = \frac{1 - 1/r}{1 - 1/r^N} .$$

For every fixed $r > 1$, this value tends to $1 - 1/r$ as $N \to \infty$.

## Sources

- A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary graph theory", Communications Biology 1 (2018), article 71, Introduction and Methods ("Model", "Initialization scheme", Eqs. (1)–(2), "Amplifiers"), <https://doi.org/10.1038/s42003-018-0078-7>, PMCID PMC6123726.
- J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Fast and strong amplifiers of natural selection", Nature Communications 12 (2021), article 4009, Results ("Model", "Amplifiers and strong amplifiers", Eqs. (1)–(2)), <https://doi.org/10.1038/s41467-021-24271-w>, PMCID PMC8242091.
- The temperatures are derived here, and so is the value on $K_N$ without self-loops for $0 < r < 1$.
