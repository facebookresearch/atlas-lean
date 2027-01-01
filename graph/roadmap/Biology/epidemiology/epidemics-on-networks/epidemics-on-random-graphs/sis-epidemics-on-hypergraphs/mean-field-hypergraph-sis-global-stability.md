# Mean-field hypergraph SIS: global stability

This page concerns the mean-field approximation of the SIS epidemic on a hypergraph whose infection function is concave. It asks when the disease dies out from every initial state, in terms of the largest eigenvalue of the matrix that counts shared hyperedges.

Let $H = (V, E)$ be a hypergraph with $n$ nodes and $m$ hyperedges, incidence matrix $I \in \{0,1\}^{n\times m}$ ($I_{ih} = 1$ iff node $i$ lies in hyperedge $h$), and $W = I I^{\top}$, so $W_{ij}$ counts the hyperedges containing both $i$ and $j$. In the hypergraph SIS model a susceptible node $i$ becomes infected at rate $\beta \sum_{h} I_{ih}\, f\big(\sum_j X_j I_{jh}\big)$, where $\beta > 0$ is a constant, $X_j \in \{0,1\}$ is the infection state of node $j$ ($X_j = 1$ when $j$ is infected), $f : \mathbb{R}_+ \to \mathbb{R}_+$ satisfies $f(0) = 0$ and is $C^1$ near $0$, and infected nodes recover at rate $\delta > 0$. The **mean-field approximation** for $p_i(t) \approx \Pr(X_i(t) = 1)$ is

$$\dot p_i = \beta \sum_{h} I_{ih}\, f\Big(\sum_j p_j I_{jh}\Big)(1 - p_i) - \delta p_i, \qquad p_i(0) \in [0,1].$$

Write $p = (p_1, \dots, p_n)$. Let $\lambda(W)$ denote the largest eigenvalue of the symmetric matrix $W$, and let $f'(0)$ be the derivative of $f$ at $0$.

**Theorem.** Suppose $\lambda(W)\, f'(0)\, \beta / \delta < 1$. If in addition $f$ is concave, then $p(t) \to 0$ for every initial condition in $[0,1]^n$.

## Sources

- D. J. Higham, H.-L. de Kergorlay, "Epidemics on hypergraphs: spectral thresholds for extinction", Proceedings of the Royal Society A 477 (2021) 20210232, Eqs. (3.1), (3.2), (4.1), Theorem 6.5, <https://doi.org/10.1098/rspa.2021.0232>, PMCID PMC8355667.
