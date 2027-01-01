# Temperature of a vertex

Let $G$ be a graph on $N$ vertices with edge weights, where $w_{ij}$ is the weight of the edge from $i$ to $j$ (directed edges and self-loops $w_{ii}$ allowed). The *temperature* of the vertex $h$ is

$$t_h = \sum_{i} \frac{w_{ih}}{\sum_j w_{ij}} .$$

When the weights are nonnegative and every vertex has positive total outgoing weight, $w_{ih} / \sum_j w_{ij}$ is the probability that an offspring of the individual at $i$ replaces the individual at $h$. So $t_h$ is the expected number of times $h$ is replaced when every individual reproduces once.

As a definition, the formula takes arbitrary real weights, and a quotient by $0$ is read as $0$.

## Sources

- A. Pavlogiannis, J. Tkadlec, K. Chatterjee and M. A. Nowak, "Construction of arbitrarily strong amplifiers of natural selection using evolutionary graph theory", Communications Biology 1 (2018), article 71, Introduction and Methods ("Model", "Initialization scheme", Eqs. (1)–(2), "Amplifiers"), <https://doi.org/10.1038/s42003-018-0078-7>, PMCID PMC6123726.
