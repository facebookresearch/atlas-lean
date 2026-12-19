# Isothermal theorem for every initial set of mutants

In the model of Lieberman, Hauert and Nowak (2005), $N \ge 1$ individuals occupy the vertices of a graph with weights $w_{ij} \ge 0$, $\sum_j w_{ij} = 1$; at each step an individual $i$ is chosen to reproduce with probability proportional to its fitness (mutant $r$, resident $1$) and its offspring replaces $j$ with probability $w_{ij}$. The fixation probabilities $\varphi(S)$, for the sets $S$ of initially mutant vertices, are the solutions of the [absorption equations](../../population-dynamics/isothermal-theorem-for-evolutionary-graph-dynami/is-fixation-function.md) of this process: $\varphi(\emptyset) = 0$, $\varphi$ of the whole vertex set is $1$, and for every other $S$, $\varphi(S) = \sum_{i,j} \frac{f_i}{\sum_k f_k}\, w_{ij}\, \varphi(S_{i \to j})$, where $f_i$ is the fitness of the individual at $i$ in state $S$ and $S_{i \to j}$ is the set of mutants after the offspring of $i$ replaces $j$. Write $\rho_N(r, k) = (1 - r^{-k})/(1 - r^{-N})$, with $\rho_N(1, k) = k/N$, for the [Moran fixation probability](moran-fixation.md) from $k$ mutants in a well-mixed population.

**Theorem.** Let $W = (w_{ij})$ be doubly stochastic (every column sum is $1$ too: every vertex has temperature $T_j = \sum_i w_{ij} = 1$) and irreducible (the graph of positive weights is strongly connected), and let $r > 0$. Then the absorption equations have a solution, and every solution satisfies $\varphi(S) = \rho_N(r, |S|)$ for every set $S$ of vertices. In particular a single mutant at a uniformly random vertex fixes with probability $\frac1N \sum_v \varphi(\{v\}) = \rho_N(r, 1)$, for every $r > 0$, $r = 1$ included.

## Related topics

- [Isothermal theorem, "if" direction](../../population-dynamics/isothermal-theorem-for-evolutionary-graph-dynami/average-fixation-eq-moran-fixation.md): for $r \ne 1$, the single-mutant statement at a uniformly random vertex.

## Sources

- E. Lieberman, C. Hauert and M. A. Nowak, Evolutionary dynamics on graphs, Nature 433 (2005), 312–316, p. 313. <https://doi.org/10.1038/nature03204>
- B. Adlam and M. A. Nowak, "Universality of fixation probabilities in randomly structured populations", Sci. Rep. 4 (2014) 6692, Supplementary Information, Section 1, Theorem 1.1. The source states the theorem, after Lieberman, Hauert and Nowak, for doubly stochastic $W$ and a mutant placed at a uniformly random vertex; the irreducibility hypothesis is added here, and the statement for every set $S$, the case $r = 1$ and the existence of a solution are derived here.
