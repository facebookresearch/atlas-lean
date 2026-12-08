# Exponential bound on the stationary bulk mass

This page concerns the finite-population Markov chain of social foragers under full recruitment with Michaelis–Menten success at each site. It asks how much stationary probability lies on allocations that occupy every site as the number of foragers grows.

**Finite-population model.** With $\xi$ foragers and $m$ sites, $U_{i,n}$ fly to site $i$ in round $n$ and $V_{i,n} \sim \mathrm{Bin}\big(U_{i,n}, \phi_i(U_{i,n}/\xi)\big)$ succeed. Here $f_i(x) = x\phi_i(x)$ is the Michaelis–Menten response $f_i(x) = K_ix/(K_i + x)$, so $\phi_i(x) = K_i/(K_i + x)$, with resource abundances $K_i > 0$. Successful foragers return to their site. With recruitment probability $\rho = 1$, each unsuccessful forager is recruited to site $i$ with probability $V_{i,n}/R_n$, $R_n = \sum_i V_{i,n}$, and all foragers are reassigned uniformly if all fail. The states are the vectors $\mathbf x = (x_1,\dots,x_m)$ of non-negative integers with $\sum_i x_i = \xi$. This is a finite Markov chain with a unique stationary distribution $\pi$.

Split the state space into the bulk $\mathcal{B}$ (every site occupied, all $x_i > 0$) and the edges $\mathcal{E}$ (some site empty). Write $\pi_{\mathcal{B}}$ for the restriction of $\pi$ to $\mathcal{B}$, so $\|\pi_{\mathcal{B}}\|_1 = \sum_{\mathbf x \in \mathcal{B}} \pi(\mathbf x)$. The ideal free allocation, which gives every site the same success probability ($u_i = K_i/\sum_j K_j$ for this response), occupies every site. Let $\alpha_* = 1/(1 + K_{\min})$ with $K_{\min} = \min_i K_i$, an upper bound on the per-forager failure probability (since $1 - \phi_i(x) = x/(K_i + x) \le 1/(1 + K_i)$ for $x \le 1$). For other responses it need not be one: $f(x) = 1 - e^{-x/10}$ satisfies the general conditions with $K = 1$, yet with every forager at that site each fails with probability $e^{-0.1} \approx 0.90 > \alpha_* = 1/2$. Let $\beta_* = \min_{\mathbf{u}}\max_i G_i(\mathbf{u}) \in (\alpha_*, 1]$ over the simplex of $\mathbf u$ with $u_i \ge 0$ and $\sum_i u_i = 1$, where $G_i(\mathbf u) = \bigl(u_i/(u_i + K_i)\bigr)^{u_i}$ (with $0^0 = 1$).

**Proposition.** For finite $\xi$, $\rho = 1$ and the Michaelis–Menten response $f_i(x) = K_ix/(K_i + x)$ with $K_i > 0$, the stationary mass of the bulk satisfies $\|\pi_{\mathcal{B}}\|_1 \le 2(\alpha_*/\beta_*)^\xi \to 0$ as $\xi \to \infty$: the stationary distribution concentrates on edge states, and not near the ideal free allocation.

**Remark.** By the source's escape-time approximation (Section 4.1) and its numerics, the mass sits mostly at the state with all foragers at the most abundant site. This is not proved.

## Proof sketch

With finitely many foragers and $\rho = 1$, demographic noise eventually empties sites. An emptied site is re-discovered only after a round in which all foragers fail, which has probability at most $\alpha_*^\xi$ ((4.13)–(4.15) of the preprint).

## Sources

- Hyunjoong Kim, Yoichiro Mori and Joshua B. Plotkin, "Finite Population Size Effects on Optimal Communication for Social Foragers", *SIAM Journal on Applied Mathematics* 84 (2024), 915–939, <https://doi.org/10.1137/23m1590007>. Preprint version: arXiv:2308.00298 (2023), Section 4.2 (proposition bounding $\|\pi_{\mathcal{B}}\|_1$), <https://doi.org/10.48550/arXiv.2308.00298>.
