# Categorical projection onto a fixed grid

The categorical projection maps a law on the real line to a law on a fixed finite grid. If the grid has one point, every law goes to the unit mass at that point. Otherwise mass outside the grid goes to the nearest endpoint, an atom at a grid point stays there, and an atom strictly between two adjacent grid points is split between them by linear interpolation.

Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers; for $K = 1$ this means $a = z_1 = b$, and then $h_1 \equiv 1$ below and every law goes to $\delta_a$. For $i = 1, \dots, K$ let $h_i : \mathbb{R} \to [0,1]$ be the hat function

$$h_i(w) = \begin{cases} \dfrac{w - z_{i-1}}{z_i - z_{i-1}} & w \in [z_{i-1}, z_i], \ i > 1, \\ \dfrac{z_{i+1} - w}{z_{i+1} - z_i} & w \in [z_i, z_{i+1}], \ i < K, \\ 1 & w \le z_1 \text{ and } i = 1, \text{ or } w \ge z_K \text{ and } i = K, \\ 0 & \text{otherwise,} \end{cases}$$

where every denominator is positive because the grid is strictly increasing. The categorical projection of a Borel probability measure $\nu$ on $\mathbb{R}$ is

$$\Pi_{\mathcal{C}} \nu = \sum_{i=1}^K \Bigl( \int h_i \, d\nu \Bigr) \delta_{z_i},$$

a probability measure on $\{z_1, \dots, z_K\}$ because the hat functions satisfy $\sum_i h_i \equiv 1$.

## Remarks

The source's claims beyond the statement above. In Rowland and coauthors' description, a point mass outside the grid is moved to the nearest endpoint, one at a grid point is kept, and one strictly between two adjacent grid points is interpolated between them; for a grid with one point only the first two cases occur. The projection extends by averaging over the input law and applies separately to each return distribution (Section 3.3, eq. (7)). At a nonfinal grid point the projected distribution function averages the input's distribution function over the next grid interval; at the last grid point it is one (Proposition 6).

## Expansion

For $z_i \le t < z_{i+1}$ the projected distribution function is $\sum_{j \le i} \int h_j \, d\nu = \int \bigl( \mathbf{1}_{w \le z_i} + \mathbf{1}_{z_i < w \le z_{i+1}} \frac{z_{i+1} - w}{z_{i+1} - z_i} \bigr) \nu(dw)$. By Fubini this equals the average of $F_\nu$ over $[z_i, z_{i+1}]$, because $\int_{z_i}^{z_{i+1}} \mathbf{1}_{w \le s} \, ds$ is $z_{i+1} - z_i$ for $w \le z_i$, $z_{i+1} - w$ for $z_i < w \le z_{i+1}$, and $0$ beyond.

Algorithm 1 of Bellemare, Dabney and Munos computes the split for an equally spaced grid with $l = \lfloor b_j \rfloor$ and $u = \lceil b_j \rceil$; when $b_j$ is an integer both weights $u - b_j$ and $b_j - l$ vanish and the atom's mass is lost. Their eq. (7) and the definition here do not have that defect.

## Sources

- M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical Distributional Reinforcement Learning*, Proceedings of the 21st International Conference on Artificial Intelligence and Statistics (AISTATS 2018); numbers from arXiv:1802.08163v1, <https://arxiv.org/abs/1802.08163v1>: Section 3.3, eq. (7), and appendix Section 7, Proposition 6.
- M. G. Bellemare, W. Dabney and R. Munos, *A Distributional Perspective on Reinforcement Learning*, Proceedings of the 34th International Conference on Machine Learning (ICML 2017); numbers from arXiv:1707.06887v1, <https://arxiv.org/abs/1707.06887v1>: Section 4.1 (the support $\{z_i\}$), Section 4.2, eq. (7), and Algorithm 1.
