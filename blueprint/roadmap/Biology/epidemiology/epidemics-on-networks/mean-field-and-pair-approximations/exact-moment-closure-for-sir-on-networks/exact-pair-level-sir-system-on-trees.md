# Exact pair-level SIR system on trees

This page concerns Markovian SIR epidemics on a directed network whose underlying undirected graph has no cycles. It asks whether the closed system of equations for single-node and pair probabilities, built with pair-level closures, describes the stochastic model exactly.

**Model.** Let $D = (V, A)$ be a directed graph on $N$ nodes. An infectious node $j$ makes infectious contacts to node $i$ by a Poisson process of rate $T_{ij} \ge 0$, with $T_{ij} > 0$ iff $(j,i) \in A$ and $T_{ii} = 0$; a susceptible node receiving a contact becomes infectious, and node $i$ recovers after an exponential time with rate $\gamma_i$ (recovered is absorbing). Initial node states are statistically independent.

**Notation.** $S_i, I_i$ denote the indicators of node $i$ being susceptible or infectious. A product such as $S_iI_j$ is the indicator that node $i$ is susceptible and node $j$ is infectious, and $S_iS_j$ is the indicator that both are susceptible. Angle brackets denote expectation, so $\langle S_iI_j\rangle$ is the probability of that pair state at time $t$, and $\frac{d}{dt}$ is the derivative with respect to $t$. The sums over $j$ and $k$ run over all nodes $1, \dots, N$, with the stated exclusions.

**Tree networks.** The underlying undirected graph of $D$ is obtained by replacing every arc by an undirected edge. It is a forest when it has no cycle.

**Theorem.** If the underlying undirected graph of $D$ is a forest, the following pair-level system is exact:
$$ \begin{aligned} \frac{d}{dt}\langle S_i\rangle &= -\textstyle\sum_j T_{ij}\langle S_iI_j\rangle, \qquad \frac{d}{dt}\langle I_i\rangle = \textstyle\sum_j T_{ij}\langle S_iI_j\rangle - \gamma_i\langle I_i\rangle,\\ \frac{d}{dt}\langle S_iI_j\rangle &= \textstyle\sum_{k\ne i} T_{jk}\frac{\langle S_iS_j\rangle\langle S_jI_k\rangle}{\langle S_j\rangle} - \sum_{k \ne j} T_{ik}\frac{\langle S_iI_k\rangle\langle S_iI_j\rangle}{\langle S_i\rangle} - (T_{ij} + \gamma_j)\langle S_iI_j\rangle,\\ \frac{d}{dt}\langle S_iS_j\rangle &= -\textstyle\sum_{k\ne j} T_{ik}\frac{\langle S_iS_j\rangle\langle S_iI_k\rangle}{\langle S_i\rangle} - \sum_{k \ne i} T_{jk}\frac{\langle S_iS_j\rangle\langle S_jI_k\rangle}{\langle S_j\rangle}. \end{aligned} $$

## Expansion

The master equation gives, for every subsystem state, a rate equation involving states of the same size and states with one extra infectious neighbour from outside the subsystem; starting from $S$/$I$ singletons no recovered nodes ever enter the hierarchy. On a tree every node $j$ separates its neighbours, so each triple term $\langle S_iS_jI_k\rangle$ and $\langle S_iI_jI_k\rangle$ arising at pair level factorizes by the exact closure with $Z = \{j\}$ or $Z = \{i\}$, giving the tree result.

## Sources

- Kieran J. Sharkey, Robert R. Wilkinson, "Complete hierarchies of SIR models on arbitrary networks with exact and approximate moment closure", arXiv:1501.06353 (2015), Section 3.2 (Example 1, Theorem 3.2). <https://doi.org/10.48550/arXiv.1501.06353>. Published version: Mathematical Biosciences 264 (2015), 74–85, <https://doi.org/10.1016/j.mbs.2015.03.008>; locators above refer to the arXiv version.
