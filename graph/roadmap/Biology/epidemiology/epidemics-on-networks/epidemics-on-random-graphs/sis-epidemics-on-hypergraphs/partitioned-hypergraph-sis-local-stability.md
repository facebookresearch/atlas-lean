# Partitioned hypergraph SIS: local stability

This page concerns the mean-field SIS epidemic on a hypergraph whose hyperedges fall into categories, each with its own infection function. It asks when the disease-free state is stable against small initial infections, in terms of a weighted sum of the categories' co-membership matrices.

Let $H = (V, E)$ be a hypergraph with $n$ nodes whose hyperedges are split into $K$ disjoint categories. For category $k$, let $I^{(k)}$ be its incidence matrix ($I^{(k)}_{ih} = 1$ iff node $i$ lies in hyperedge $h$ of category $k$), let $W^{(k)} = I^{(k)} I^{(k)\top}$, so $W^{(k)}_{ij}$ counts the category-$k$ hyperedges containing both $i$ and $j$, and let $f_k : \mathbb{R}_+ \to \mathbb{R}_+$ be its infection function, with $f_k(0) = 0$ and $f_k$ of class $C^1$ near $0$. A susceptible node $i$ becomes infected at rate $\beta \sum_{k} \sum_{h} I^{(k)}_{ih}\, f_k\big(\sum_j X_j I^{(k)}_{jh}\big)$, where $\beta > 0$ is a constant and $X_j \in \{0,1\}$ is the infection state of node $j$, and infected nodes recover at rate $\delta > 0$. The mean-field approximation for $p_i(t) \approx \Pr(X_i(t) = 1)$ is

$$\dot p_i = \beta \sum_{k=1}^{K} \sum_{h} I^{(k)}_{ih}\, f_k\Big(\sum_j p_j I^{(k)}_{jh}\Big)(1 - p_i) - \delta p_i, \qquad p_i(0) \in [0,1].$$

Write $p = (p_1, \dots, p_n)$. For a symmetric matrix $M$, $\lambda(M)$ denotes its largest eigenvalue, and $f_k'(0)$ is the derivative of $f_k$ at $0$. The state $p = 0$ is *locally asymptotically stable* if there is $\gamma > 0$ such that $\|p(0)\| < \gamma$ implies $\|p(t)\| \to 0$ as $t \to \infty$, where $\|\cdot\|$ is the Euclidean norm.

**Theorem.** If

$$\lambda\Big(\sum_{k=1}^{K} f_k'(0)\, W^{(k)}\Big)\, \frac{\beta}{\delta} < 1 ,$$

then the disease-free state $p = 0$ is locally asymptotically stable.

## Sources

- D. J. Higham, H.-L. de Kergorlay, "Epidemics on hypergraphs: spectral thresholds for extinction", Proceedings of the Royal Society A 477 (2021) 20210232, Eqs. (3.1), (3.2), (4.1), Theorem 6.2, <https://doi.org/10.1098/rspa.2021.0232>, PMCID PMC8355667.
