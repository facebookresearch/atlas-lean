# Strongly connected isothermal graphs are not amplifiers

Let $G$ be a graph on $N \ge 1$ vertices with nonnegative edge weights $w_{ij}$ (directed edges and self-loops allowed) such that every vertex has positive total outgoing weight. Suppose that $G$ is

- *strongly connected*: every vertex is reachable from every other along edges of positive weight (for undirected graphs, connected);
- *isothermal*: every vertex $h$ has [temperature](temperature-of-a-vertex.md) $t_h = 1$.

**Theorem.** For every $r > 0$ with $r \ne 1$, a single mutant of fitness $r$ in the birth–death Moran process on $G$ has exactly the [well-mixed fixation probability](../../../../isothermal-theorem-for-evolutionary-graph-dynami/moran-fixation.md) under both [uniform](fixation-probability-under-uniform-initialization.md) and [temperature initialization](fixation-probability-under-temperature-initialization.md):

$$\rho(G, r, \mathrm U) = \rho(G, r, \mathrm T) = \frac{1 - 1/r}{1 - 1/r^N} .$$

So $G$ is neither a [uniform amplifier](uniform-amplifier.md) nor a [temperature amplifier](temperature-amplifier.md).

This is the ["if" direction of the isothermal theorem](../../../../isothermal-theorem-for-evolutionary-graph-dynami/average-fixation-eq-moran-fixation.md) for weights that need not sum to $1$ at each vertex, and for both initializations. Strong connectivity cannot be dropped: see [two disjoint cliques](two-disjoint-cliques-never-fix.md).

## Sources

- A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary graph theory", Communications Biology 1 (2018), article 71, Introduction and Methods ("Model", "Initialization scheme", Eqs. (1)–(2), "Amplifiers"), <https://doi.org/10.1038/s42003-018-0078-7>, PMCID PMC6123726.
- The hypotheses of strong connectivity and of positive total outgoing weight are added here.
