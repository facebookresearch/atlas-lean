# Full recruitment is optimal in infinite colonies

This page concerns the infinite-population model of central-place social foragers with Michaelis–Menten success at each site. It asks which recruitment probability, the chance that an unsuccessful forager is sent to a site where others succeeded, gives the colony the largest long-term reward rate.

**Infinite-population model.** Foragers leave a central nest each round for one of $m$ sites. If a fraction $u_i$ goes to site $i$, a fraction $f_i(u_i)$ succeeds, where $f_i(x) = x\phi_i(x)$ and $\phi_i$ is the per-forager success probability. The general conditions on the response are $f_i(0) = 0$, $f_i(x) < x$ for $x > 0$, $f_i' > 0$, $f_i'' < 0$ and $f_i(x) \to K_i < \infty$. The Michaelis–Menten response is $f_i(x) = K_ix/(K_i + x)$, so $\phi_i(x) = K_i/(K_i + x)$, with $K_i > 0$ the resource abundance at site $i$. Resources are uniform when all $K_i$ are equal. Write $u_{i,n}$ for the fraction at site $i$ in round $n$, $\mathbf{u}_n = (u_{1,n},\dots,u_{m,n})^{\mathrm T}$, $\mathbf{f}(\mathbf{u}_n) = (f_1(u_{1,n}),\dots,f_m(u_{m,n}))^{\mathrm T}$, $\mathbf{1} = (1,\dots,1)^{\mathrm T}$, and $\langle\cdot,\cdot\rangle$ for the standard inner product. Successful foragers return to their site. The unsuccessful fraction $1 - r_n$, $r_n = \sum_i f_i(u_{i,n})$, is recruited to site $i$ with probability $\rho f_i/r_n$ (communication, $\rho \in [0,1]$) or spreads uniformly with probability $(1-\rho)/m$:

$$\mathbf{u}_{n+1} = \mathbf{f}(\mathbf{u}_n) + \big(1 - \langle\mathbf{1}, \mathbf{f}(\mathbf{u}_n)\rangle\big)\Big(\frac{\rho\,\mathbf{f}(\mathbf{u}_n)}{\langle\mathbf{1}, \mathbf{f}(\mathbf{u}_n)\rangle} + \frac{1-\rho}{m}\mathbf{1}\Big), \qquad \langle\mathbf{1}, \mathbf{u}_n\rangle = 1.$$

**Reward rate.** The long-term reward rate is $\mu(\rho) = \lim_n r_n$, the value of $r = \sum_i f_i(u_i)$ at a steady state $\mathbf u$ of the map. For $0 \le \rho < 1$ the steady state is unique. At $\rho = 1$ there are several steady states, because a site that holds no foragers stays empty. Here $\mu(1)$ is taken at the full-support steady state $u_i = K_i/\sum_j K_j$ for all $i$, which is the limit of the steady states for $\rho < 1$ as $\rho \to 1$; so $\mu(1) = \lim_{\rho\to1}\mu(\rho) = \sum_j K_j/(1 + \sum_j K_j)$ and $\mu$ is continuous on $[0,1]$. Let $\rho^*$ denote the recruitment probability in $[0,1]$ that maximizes $\mu$.

**Critical condition.** The constrained maximization of $\sum_i f_i(u_i)$ is taken over allocations with $u_i \ge 0$ and $\sum_i u_i = 1$. Its critical condition with Lagrange multiplier $z$ is $f_i'(u_i) = z$ for $i = 1,\dots,m$, which for the Michaelis–Menten response reads $\phi_i(u_i)^2 = z$ because there $f_i' = \phi_i^2$.

**Theorem.** For the Michaelis–Menten response $f_i(x) = K_ix/(K_i + x)$ with $K_i > 0$, the full-support steady state at $\rho = 1$ satisfies the critical condition $\phi_i(u_i)^2 = z$ on all $m$ sites of the constrained maximization of $\sum_i f_i(u_i)$, so $\rho^* = 1$ maximizes $\mu$ (uniquely unless resources are uniform, when $\mu$ does not depend on $\rho$): with infinitely many foragers, full communication is optimal.

**Scope.** This is stated for the Michaelis–Menten response because the source's critical condition uses $f_i' = \phi_i^2$, which holds for $f_i = x\phi_i$ only when $x\phi_i' = -\phi_i(1 - \phi_i)$, that is $\phi_i = K_i/(K_i + x)$. For other responses meeting the general conditions, the maximizer solves $f_i'(u_i) = z$ while the $\rho \to 1$ steady state equalizes $\phi_i(u_i)$, and the two differ in general (for example $f_1(x) = x/(1 + x)$, $f_2(x) = 1 - e^{-x}$).

## Proof sketch

As $\rho \uparrow 1$ the fixed point approaches the full-support allocation that equalizes $\phi_i$ across all sites, which for the Michaelis–Menten response equalizes the marginal success $f_i' = \phi_i^2$ and is therefore the reward maximizer.

## Sources

- Hyunjoong Kim, Yoichiro Mori and Joshua B. Plotkin, "Finite Population Size Effects on Optimal Communication for Social Foragers", *SIAM Journal on Applied Mathematics* 84 (2024), 915–939, <https://doi.org/10.1137/23m1590007>. Preprint version: arXiv:2308.00298 (2023), Section 1.1 (summary of results), Section 2 (steady states at $\rho = 1$ and their limit as $\rho \to 1$) and Section 2.3 (long-term reward rate and its critical condition), <https://doi.org/10.48550/arXiv.2308.00298>.
