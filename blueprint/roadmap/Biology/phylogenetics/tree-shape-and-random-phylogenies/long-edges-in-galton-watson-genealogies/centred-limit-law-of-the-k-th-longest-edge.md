# Centred limit law of the k-th longest edge

This page concerns the genealogical tree of a supercritical continuous-time Galton–Watson process. It asks for the limiting law, conditionally on survival, of the k-th longest pendant, interior and overall edge lengths after they are centred by a linear function of time.

**Setting.** A continuous-time Galton–Watson process starts from one particle; each particle lives an $\mathrm{Exp}(\beta)$ time and is then replaced by $\xi$ offspring with $\mathbb{P}(\xi = k) = p_k$, independently. Assume $m = \mathbb{E}\xi > 1$ and $\mathbb{E}[\xi\log\xi] < \infty$. Let $N_t$ be the population size, so $M_t = e^{-(m-1)\beta t}N_t$ is a martingale with limit $M_\infty$, positive exactly on survival, the event that $N_t > 0$ for all $t \ge 0$. The genealogical tree $\mathcal{T}_t$ has one edge per particle born by time $t$, of length that particle's life span up to time $t$; *pendant* edges belong to particles alive at $t$ and *interior* edges to the others. Let $L_t^{(k)}$, $\hat L_t^{(k)}$, $\tilde L_t^{(k)}$ be the $k$-th longest pendant, interior and overall edge lengths of $\mathcal{T}_t$. Put

$$\alpha^* = 1 - \frac1m.$$

Write $\Rightarrow$ for convergence in distribution.

**Theorem.** Conditionally on survival, as $t \to \infty$, for every $k \ge 1$, $L_t^{(k)} - \alpha^* t \Rightarrow W^{(k)}$ with

$$\mathbb{P}\big(W^{(k)} \le x \mid \text{survival}\big) = \mathbb{E}\Big[\sum_{j=0}^{k-1}\frac{\big(e^{-m\beta x}M_\infty\big)^j}{j!}\,e^{-e^{-m\beta x}M_\infty}\ \Big|\ M_\infty > 0\Big], \qquad x \in \mathbb{R},$$

and likewise for interior and overall edges with $M_\infty$ replaced by $M_\infty/(m-1)$ and $mM_\infty/(m-1)$.

## Sources

- Sergey Bocharov and Simon C. Harris, "Long edges in Galton–Watson trees", *Journal of Applied Probability* 62 (2025), 1053–1068, <https://doi.org/10.1017/jpr.2024.110>. Preprint version: arXiv:2308.16168 (2023), Corollary 1.4, <https://doi.org/10.48550/arXiv.2308.16168>.
