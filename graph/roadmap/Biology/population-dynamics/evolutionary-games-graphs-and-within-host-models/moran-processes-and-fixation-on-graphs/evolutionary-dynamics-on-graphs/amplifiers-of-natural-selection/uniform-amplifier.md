# Uniform amplifier

Let $G$ be a graph on $N$ vertices with edge weights (directed edges and self-loops allowed), and let $\rho(G, r, \mathrm U)$ be the [fixation probability under uniform initialization](fixation-probability-under-uniform-initialization.md) of a single mutant of fitness $r$ in the birth–death Moran process on $G$. The graph $G$ is a *uniform amplifier* if

$$\rho(G, r, \mathrm U) > \frac{1 - 1/r}{1 - 1/r^N} \qquad \text{for every } r > 1 .$$

The right-hand side is the [Moran fixation probability](../../../../isothermal-theorem-for-evolutionary-graph-dynami/moran-fixation.md) of a well-mixed population. For $N \ge 2$ it is [the fixation probability on the complete graph](fixation-probability-on-the-complete-graph.md) $K_N$.

As a definition, the condition is read for any $N \ge 0$ and arbitrary real edge weights. For $N = 0$ both sides are $0$, since a quotient by $0$ is read as $0$. They are then not fixation probabilities of a population, and the condition fails.

## Sources

- A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary graph theory", Communications Biology 1 (2018), article 71, Introduction and Methods ("Model", "Initialization scheme", Eqs. (1)–(2), "Amplifiers"), <https://doi.org/10.1038/s42003-018-0078-7>, PMCID PMC6123726.
- J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Fast and strong amplifiers of natural selection", Nature Communications 12 (2021), article 4009, Results ("Model", "Amplifiers and strong amplifiers", Eqs. (1)–(2)), <https://doi.org/10.1038/s41467-021-24271-w>, PMCID PMC8242091.
