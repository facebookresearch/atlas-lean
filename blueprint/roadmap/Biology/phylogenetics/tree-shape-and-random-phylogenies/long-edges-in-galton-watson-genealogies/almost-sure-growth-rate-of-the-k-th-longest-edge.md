# Almost-sure growth rate of the k-th longest edge

This page concerns the genealogical tree of a supercritical continuous-time Galton–Watson process. It asks at what linear rate in time the k-th longest pendant, interior and overall edges grow, almost surely on the event that the population survives.

**Setting.** A continuous-time Galton–Watson process starts from one particle; each particle lives an $\mathrm{Exp}(\beta)$ time and is then replaced by $\xi$ offspring with $\mathbb{P}(\xi = k) = p_k$, independently. Assume $m = \mathbb{E}\xi > 1$ and $\mathbb{E}[\xi\log\xi] < \infty$. Let $N_t$ be the population size; survival is the event that $N_t > 0$ for all $t \ge 0$. The genealogical tree $\mathcal{T}_t$ has one edge per particle born by time $t$, of length that particle's life span up to time $t$; *pendant* edges belong to particles alive at $t$ and *interior* edges to the others. Let $L_t^{(k)}$, $\hat L_t^{(k)}$, $\tilde L_t^{(k)}$ be the $k$-th longest pendant, interior and overall edge lengths of $\mathcal{T}_t$. Put

$$\alpha^* = 1 - \frac1m.$$

**Theorem.** Fix $k \ge 1$ and let $t \to \infty$. Almost surely on survival, $L_t^{(k)}/t$, $\hat L_t^{(k)}/t$ and $\tilde L_t^{(k)}/t$ all converge to $\alpha^*$.

## Sources

- Sergey Bocharov and Simon C. Harris, "Long edges in Galton–Watson trees", *Journal of Applied Probability* 62 (2025), 1053–1068, <https://doi.org/10.1017/jpr.2024.110>. Preprint version: arXiv:2308.16168 (2023), Theorem 1.6, <https://doi.org/10.48550/arXiv.2308.16168>.
