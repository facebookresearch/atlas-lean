# Categorical projection onto a fixed grid

The categorical projection maps a law on the real line to a law on a fixed finite grid. Each atom's mass is split between the two neighbouring grid points by linear interpolation, and mass outside the grid goes to the nearest endpoint.

Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers. For $i = 1, \dots, K$ let $h_i : \mathbb{R} \to [0,1]$ be the hat function

$$h_i(w) = \begin{cases} \dfrac{w - z_{i-1}}{z_i - z_{i-1}} & w \in [z_{i-1}, z_i], \ i > 1, \\ \dfrac{z_{i+1} - w}{z_{i+1} - z_i} & w \in [z_i, z_{i+1}], \ i < K, \\ 1 & w \le z_1 \text{ and } i = 1, \text{ or } w \ge z_K \text{ and } i = K, \\ 0 & \text{otherwise,} \end{cases}$$

where every denominator is positive because the grid is strictly increasing. The categorical projection of a Borel probability measure $\nu$ on $\mathbb{R}$ is

$$\Pi_{\mathcal{C}} \nu = \sum_{i=1}^K \Bigl( \int h_i \, d\nu \Bigr) \delta_{z_i},$$

a probability measure on $\{z_1, \dots, z_K\}$ because the hat functions satisfy $\sum_i h_i \equiv 1$.

## Remarks

The source's claims beyond the statement above. Rowland and coauthors write that the projection "was defined by Bellemare et al. [2017a] as follows for single Dirac measures:

$$\Pi_{\mathcal{C}}(\delta_y) = \begin{cases} \delta_{z_1} & y \le z_1, \\ \dfrac{z_{i+1} - y}{z_{i+1} - z_i}\, \delta_{z_i} + \dfrac{y - z_i}{z_{i+1} - z_i}\, \delta_{z_{i+1}} & z_i < y \le z_{i+1}, \\ \delta_{z_K} & y > z_K, \end{cases} \qquad (7)$$

and extended affinely to finite mixtures of Dirac measures, so that for a mixture of Diracs $\sum_{i=1}^N p_i \delta_{y_i}$, we have $\Pi_{\mathcal{C}}\big(\sum_{i=1}^N p_i \delta_{y_i}\big) = \sum_{i=1}^N p_i \Pi_{\mathcal{C}}(\delta_{y_i})$" and "In general we will abuse notation, and use $\Pi_{\mathcal{C}}$ to denote the projection operator for individual distributions, and also the operator on return distribution functions $\mathscr{P}(\mathbb{R})^{\mathcal{X} \times \mathcal{A}} \to \mathcal{P}^{\mathcal{X} \times \mathcal{A}}$, which applies the former projection to each distribution in the return distribution function" (Section 3.3, p. 5). Their Proposition 6 states: "Then defining $\Pi_{\mathcal{C}} \nu = \sum_{i=1}^K \mathbb{E}_{w \sim \nu}[h_{z_i}(w)]\delta_{z_i}$ for all probability distributions $\nu \in \mathscr{P}(\mathbb{R})$, is consistent with the earlier definition in (7) for mixtures of Diracs. Further, $F_{\Pi_{\mathcal{C}} \nu}(z_i)$ is equal to the average value of $F_\nu$ in the interval $[z_i, z_{i+1}]$, for $i = 1, \dots, K-1$, and $F_{\Pi_{\mathcal{C}} \nu}(z_K) = 1$" (Proposition 6, p. 10).

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 3.3, eq. (7), and appendix Section 7, Proposition 6.
- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017); numbers from arXiv:1707.06887v1, <https://arxiv.org/abs/1707.06887v1>: Section 4.1 (the support $\{z_i\}$), Section 4.2, eq. (7), and Algorithm 1.
