# Fixation probability under uniform initialization

**Model.** Let $G$ be a graph on $N \ge 1$ vertices with nonnegative edge weights $w_{ij}$ (directed edges and self-loops $w_{ii}$ allowed) such that every vertex has positive total outgoing weight. Each vertex holds one individual, a resident of fitness $1$ or a mutant of fitness $r > 0$; write $f_i$ for the fitness at vertex $i$. In each step of the **birth–death Moran process**, vertex $i$ is chosen to reproduce with probability $f_i / \sum_k f_k$, an outgoing edge $(i, j)$ is chosen with probability $w_{ij} / \sum_k w_{ik}$, and the offspring replaces the occupant of $j$ ([transition matrix](../bd-matrix.md)). The mutants *fix* when they occupy every vertex.

**Definition.** For a vertex $v$, let $\rho_v$ be the [probability that the mutants fix](../fixation-prob-from.md) when the process starts with a single mutant, at $v$. Under *uniform initialization* the first mutant is placed at a uniformly random vertex (mutations arising at a constant rate per site). So the fixation probability is

$$\rho(G, r, \mathrm U) = \frac1N \sum_v \rho_v .$$

As a definition, the formula takes any $N \ge 0$, arbitrary real weights and any real $r$, with a quotient by $0$ read as $0$. For $N = 0$ its value is $0$ by convention, and not the fixation probability of a population. For $N \ge 1$, $\rho_v$ is the limit, as $n \to \infty$, of the entry of the $n$-th power of the transition matrix from the mutant set $\{v\}$ to the set of all vertices, or an unspecified value when this limit does not exist.

## Sources

- A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary graph theory", Communications Biology 1 (2018), article 71, Introduction and Methods ("Model", "Initialization scheme", Eqs. (1)–(2), "Amplifiers"), <https://doi.org/10.1038/s42003-018-0078-7>, PMCID PMC6123726.
- J. Tkadlec, A. Pavlogiannis, K. Chatterjee and M. A. Nowak, "Fast and strong amplifiers of natural selection", Nature Communications 12 (2021), article 4009, Results ("Model", "Amplifiers and strong amplifiers", Eqs. (1)–(2)), <https://doi.org/10.1038/s41467-021-24271-w>, PMCID PMC8242091.
