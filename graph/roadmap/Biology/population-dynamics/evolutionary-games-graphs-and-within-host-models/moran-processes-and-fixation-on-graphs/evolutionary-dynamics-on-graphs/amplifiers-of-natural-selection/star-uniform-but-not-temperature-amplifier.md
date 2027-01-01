# The star is a uniform amplifier but not a temperature amplifier

Let $S_N$ be the star on $N$ vertices: a centre joined to each of the other $N - 1$ vertices, the leaves, with weight $1$ on every edge and no self-loops. Let $\rho(S_N, r, \mathrm U)$ and $\rho(S_N, r, \mathrm T)$ be the fixation probabilities of a single mutant of fitness $r$ in the birth–death Moran process on $S_N$, under [uniform](fixation-probability-under-uniform-initialization.md) and [temperature initialization](fixation-probability-under-temperature-initialization.md).

**Theorem.**

1. For $N \ge 3$, the centre has [temperature](temperature-of-a-vertex.md) $N - 1$ and every leaf has temperature $1/(N - 1)$.
2. For $N \ge 3$, $S_N$ is a [uniform amplifier](uniform-amplifier.md): $\rho(S_N, r, \mathrm U) > \dfrac{1 - 1/r}{1 - 1/r^N}$ for every $r > 1$.
3. For $N \ge 3$, $\rho(S_N, r, \mathrm T) < \dfrac{1 - 1/r}{1 - 1/r^N}$ for every $r > 1$. So $S_N$ is not a [temperature amplifier](temperature-amplifier.md).
4. For every fixed $r > 1$, as $N \to \infty$, $\rho(S_N, r, \mathrm U) \to 1 - 1/r^2$ and $\rho(S_N, r, \mathrm T) \to 0$.
5. $S_2$ is the complete graph $K_2$, which is not a uniform amplifier.

The right-hand side in 2 and 3 is [the fixation probability on the complete graph](fixation-probability-on-the-complete-graph.md) $K_N$. The exact fixation probabilities from the centre and from a leaf are on [the page on the star graph](../amplifiers-of-selection-on-undirected-graphs/fixation-probability-on-the-star-graph.md).

## Remarks

For $N \ge 3$, under temperature initialization the centre receives the initial mutant with probability $(N-1)/N$, compared with $1/N$ under uniform initialization.

## Sources

- A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary graph theory", Communications Biology 1 (2018), article 71, Introduction and Methods ("Model", "Initialization scheme", Eqs. (1)–(2), "Amplifiers"), <https://doi.org/10.1038/s42003-018-0078-7>, PMCID PMC6123726.
- The comparisons with the complete graph for every $N \ge 3$ and every $r > 1$, the temperatures and the case $S_2 = K_2$ are derived here.
