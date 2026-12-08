# Edge decomposition of the stationary covariance

This page concerns the linear (Langevin) approximation of the occupancy fluctuations of independent individuals, such as ion channels, that move on a first-order transition network. It asks how the stationary covariance of the occupancies splits into contributions from the network's individual edges.

Let $N_{\mathrm{tot}}$ individuals (for example ion channels) move independently among $n$ states along $m$ directed edges $k : i(k) \to j(k)$ with per-capita rates $\alpha_k > 0$. Let $e_i$ be the $i$-th standard unit vector of $\mathbb{R}^n$, and let $\zeta_k = e_{j(k)} - e_{i(k)}$ be the stoichiometry vector of edge $k$. Let $L = Q^{\top}$ be the transposed generator ($L_{ij} \geq 0$ for $i \neq j$, columns summing to zero, $Lx = \sum_k \zeta_k \alpha_k x_{i(k)}$), and let $\pi$ be the stationary distribution. Let $J_k = N_{\mathrm{tot}}\alpha_k\pi_{i(k)}$ be the stationary flux of edge $k$. Let $B_k$ be the $n \times m$ matrix whose $k$-th column is $\sqrt{J_k}\,\zeta_k$ and whose other columns vanish, and let $B = \sum_k B_k$.

The linear (Langevin, Ornstein–Uhlenbeck) approximation of the occupancy fluctuations is $dX = LX\,dt + \sum_k B_k\,dW$, where $W = (W_1, \dots, W_m)^{\top}$ collects independent standard Brownian motions, one per edge. The stationary covariance $C$ of $X$ is the covariance matrix of $X(t)$ under its stationary law, and $e^{tL}$ is the matrix exponential of $tL$.

The network is irreducible when every state can be reached from every other state along directed edges. It satisfies detailed balance when, at stationarity, each edge carries the same flux as its reverse edge. In that case $L$ has real eigenvalues and a biorthogonal eigenbasis: real triples $(w_\lambda, \lambda, v_\lambda)$ with $Lv_\lambda = \lambda v_\lambda$, $L^{\top}w_\lambda = \lambda w_\lambda$ and $w_\lambda^{\top}v_{\lambda'} = \delta_{\lambda\lambda'}$.

Let $\mathcal{Y}$ be the set of real symmetric $n \times n$ matrices whose columns sum to zero.

**Theorem.** For an irreducible network satisfying detailed balance (so $L$ has real eigenvalues and a biorthogonal eigenbasis), the stationary covariance $C$ of $X$ is the unique solution in $\mathcal{Y}$ of $LC + CL^{\top} = -BB^{\top}$, and it decomposes uniquely and linearly over edges:

$$C = \sum_{k=1}^m C_k, \qquad C_k = \int_0^\infty e^{tL} B_k B_k^{\top} \bigl(e^{tL}\bigr)^{\top}\,dt .$$

For a measurement vector $M \in \mathbb{R}^n$ (for example the indicator of conducting states), the **edge importance** of edge $k$ is its contribution $M^{\top} C_k M$ to the stationary variance of the observable $M^{\top}X$. The decomposition is exact for every irreducible first-order network, whatever its timescale separation or node occupancies.

## Expansion

Since $BB^{\top} = \sum_k B_k B_k^{\top}$ and each $B_k B_k^{\top} \in \mathcal{Y}$, linearity splits the solution into one Lyapunov solution per edge. Each integral converges because $\mathbf{1}^{\top}\zeta_k = 0$ removes the zero mode. Ranking the edges by $M^{\top}C_kM$ tells which noise sources can be dropped with least effect on the observed variance.

## Sources

- D. R. Schmidt, R. F. Galán, P. J. Thomas, "Stochastic shielding and edge importance for Markov chains with timescale separation", *PLoS Computational Biology* 14(6) (2018) e1006206. Results, "Edge importance and decomposition of the stationary observed variance": Theorem 1 (Eqs. 28–31). <https://doi.org/10.1371/journal.pcbi.1006206>. PMCID: PMC6023243.
