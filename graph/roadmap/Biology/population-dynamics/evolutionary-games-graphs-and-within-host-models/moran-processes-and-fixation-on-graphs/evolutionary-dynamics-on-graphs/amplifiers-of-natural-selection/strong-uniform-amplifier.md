# Strong uniform amplifier

Let $G_1, G_2, \dots$ be graphs with edge weights (directed edges and self-loops allowed) whose numbers of vertices are strictly increasing. Let $\rho(G_i, r, \mathrm U)$ be the [fixation probability under uniform initialization](fixation-probability-under-uniform-initialization.md) of a single mutant of fitness $r$ in the birth–death Moran process on $G_i$. The sequence is a *strong uniform amplifier* if

$$\rho(G_i, r, \mathrm U) \longrightarrow 1 \qquad (i \to \infty) \qquad \text{for every fixed } r > 1 .$$

As a definition, the condition is read for arbitrary real edge weights.

## Remarks

Strong amplification is an asymptotic notion because for fixed $N$ the fixation probability of a single mutant with $r$ close to $1$ stays near the neutral value.

## Sources

- A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary graph theory", Communications Biology 1 (2018), article 71, Introduction and Methods ("Model", "Initialization scheme", Eqs. (1)–(2), "Amplifiers"), <https://doi.org/10.1038/s42003-018-0078-7>, PMCID PMC6123726.
- J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Fast and strong amplifiers of natural selection", Nature Communications 12 (2021), article 4009, Results ("Model", "Amplifiers and strong amplifiers", Eqs. (1)–(2)), <https://doi.org/10.1038/s41467-021-24271-w>, PMCID PMC8242091.
