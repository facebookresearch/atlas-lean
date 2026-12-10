# Finite-population reward gap at full recruitment

This page concerns social foragers with Michaelis–Menten success at each site, modelled both with infinitely many foragers and with a finite colony. It compares the large-colony limit of the finite reward rate under full recruitment with the infinite-population reward rate as recruitment approaches full.

**Infinite-population model.** Foragers leave a central nest each round for one of $m$ sites. If a fraction $u_i$ goes to site $i$, a fraction $f_i(u_i)$ succeeds, with the Michaelis–Menten response $f_i(x) = K_ix/(K_i + x) = x\phi_i(x)$, $K_i > 0$ the resource abundance. Write $\mathbf{u}_n = (u_{1,n},\dots,u_{m,n})^{\mathrm T}$, $\mathbf{f}(\mathbf{u}_n) = (f_1(u_{1,n}),\dots,f_m(u_{m,n}))^{\mathrm T}$, $\mathbf{1} = (1,\dots,1)^{\mathrm T}$, and $\langle\cdot,\cdot\rangle$ for the standard inner product. Successful foragers return to their site. The unsuccessful fraction $1 - r_n$, $r_n = \sum_i f_i(u_{i,n})$, is recruited to site $i$ with probability $\rho f_i/r_n$ (communication, $\rho \in [0,1]$) or spreads uniformly with probability $(1-\rho)/m$:

$$\mathbf{u}_{n+1} = \mathbf{f}(\mathbf{u}_n) + \big(1 - \langle\mathbf{1}, \mathbf{f}(\mathbf{u}_n)\rangle\big)\Big(\frac{\rho\,\mathbf{f}(\mathbf{u}_n)}{\langle\mathbf{1}, \mathbf{f}(\mathbf{u}_n)\rangle} + \frac{1-\rho}{m}\mathbf{1}\Big), \qquad \langle\mathbf{1}, \mathbf{u}_n\rangle = 1.$$

The long-term reward rate is $\mu(\rho) = \lim_n r_n$.

**Finite-population model.** With $\xi$ foragers, $U_{i,n}$ fly to site $i$ and $V_{i,n} \sim \mathrm{Bin}\big(U_{i,n}, \phi_i(U_{i,n}/\xi)\big)$ succeed. Unsuccessful foragers are reassigned with the same recruitment rule (uniformly if all fail). This is a finite Markov chain with a unique stationary distribution for every $\rho \in [0,1]$, and $\mu_\xi(\rho)$ is the stationary expected fraction of successful foragers.

**Theorem.** For the Michaelis–Menten response $f_i(x) = K_ix/(K_i + x)$ with $K_i > 0$,

$$\lim_{\xi\to\infty}\mu_\xi(1) < \lim_{\rho\to1}\mu(\rho).$$

**Remark.** This strongly suggests, but does not prove, that $\mu_\xi$ has a boundary layer at $\rho = 1$ that sharpens as $\xi$ grows. Then an intermediate recruitment probability $\rho^* < 1$, the maximizer of $\mu_\xi$, would be optimal for large finite populations. That would follow from $\lim_{\xi\to\infty}\mu_\xi(\rho) = \mu(\rho)$ for $\rho < 1$, which is not proved. Numerically $1 - \rho^* = O(\xi^{-1})$.

## Proof sketch

With finitely many foragers and $\rho = 1$, demographic noise eventually empties sites, so the chain gets trapped in quasi-stationary edge states with all foragers at one site, whose reward is strictly below the optimum. Heuristically, any $\rho < 1$ restores exploration, which is why a small amount of non-communicated search is expected to pay off however large the colony. The proved statement is the strict gap between the two limits.

## Sources

- Hyunjoong Kim, Yoichiro Mori and Joshua B. Plotkin, "Finite Population Size Effects on Optimal Communication for Social Foragers", *SIAM Journal on Applied Mathematics* 84 (2024), 915–939, <https://doi.org/10.1137/23m1590007>. Preprint version: arXiv:2308.00298 (2023), Section 1.1, Eq. (1), and Section 4.3 (existence of intermediate optimal recruitment), <https://doi.org/10.48550/arXiv.2308.00298>.
