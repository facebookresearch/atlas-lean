# Outer solution on a homogeneous microtubule

This page concerns the limit, as the lattice spacing tends to zero, of the mean-field density of motor proteins on a homogeneous microtubule with attachment and detachment. It also asks where the traffic jam (shock) between the branch fixed by the entry rate and the branch fixed by the exit rate sits.

**Mean-field model.** On a microtubule $[0, \ell]$, the mean motor occupancy $\rho_\varepsilon(x) \in [0,1)$ of a totally asymmetric exclusion process with attachment rate $\Omega_A$, detachment rate $\Omega_D$ ($\Omega_A > \Omega_D$), constant motility $v(x) \equiv v_0$ (a homogeneous microtubule) and lattice spacing $\varepsilon$ solves

$$v_0\,\partial_x\Big(-\frac{\varepsilon}{2}\partial_x\rho_\varepsilon + \rho_\varepsilon(1 - \rho_\varepsilon)\Big) = \Omega_A - (\Omega_A + \Omega_D)\rho_\varepsilon, \qquad \rho_\varepsilon(0) = \alpha, \quad \rho_\varepsilon(\ell) = 1 - \beta,$$

with entry rate $\alpha$ and exit rate $\beta$. The **outer solution** is the pointwise limit $\rho_0 = \lim_{\varepsilon\to 0}\rho_\varepsilon$ on $[0, \ell]$. Let $g(x; s, a)$ solve the reduced first-order problem

$$v_0(1 - 2g)\,\partial_x g = \Omega_A - (\Omega_A + \Omega_D) g, \qquad g(s; s, a) = a,$$

taking for $a = 1/2$ the branch with $g > 1/2$ for $x < s$.

**Theorem.** The outer solution is
$$\rho_0(x) = \begin{cases} \alpha, & x = 0, \\ g(x; 0, \alpha), & 0 < x < \max\{0, x_J\}, \\ g(x; \ell, \max\{1/2,\ 1 - \beta\}), & \max\{0, x_J\} < x < \ell, \\ 1 - \beta, & x = \ell, \end{cases}$$
where $x_J = 0$ if $\alpha \ge 1/2$, and otherwise $x_J$ is the least $x \in [0, \ell]$ with $g(x; 0, \alpha) + g(x; \ell, \max\{1/2, 1 - \beta\}) \ge 1$ (and $x_J = \ell$ if there is none). When $0 < x_J < \ell$, $x_J$ is the position of the shock (traffic jam), where $g(x_J; 0, \alpha) + g(x_J; \ell, \max\{1/2, 1 - \beta\}) = 1$.

Theorem 1 of the source prints $x_J = \min\{x \ge 0 : g(x; 0, \alpha) + g(x; \ell, \max\{1/2, 1 - \beta\}) \le 1\}$. For $\alpha < 1/2$, the sum of the two branches lies below $1$ to the left of the shock and crosses $1$ upwards there. The source's proof shows this: $x_J$ is where the two fluxes meet, with $x_J = 0$ when the exit-branch flux lies below the entry-branch flux throughout and $x_J = \ell$ in the opposite case. Its Example 3 shows it too ($v_0 = \ell = 1$, $\Omega_A = 0.8$, $\Omega_D = 0.2$, $\alpha = 0.1$, $\beta = 0.85$, with an interior shock at $x_J \approx 0.135$, while the printed $\le$ would already give $x_J = 0$). This page therefore writes $\ge$.

## Expansion

Letting $\varepsilon \to 0$ removes the diffusion term, which leaves a first-order equation that cannot meet both boundary values. Integrating the equation shows that the flux $J = v\rho(1 - \rho) - \tfrac{\varepsilon v}{2}\rho'$ changes by $\int(\Omega_A - (\Omega_A + \Omega_D)\rho)$, so in the limit the left branch carries the entry condition and the right branch the exit condition. An internal layer (a viscous shock of Burgers type) glues the two branches where they have equal flux $\rho(1 - \rho)$, i.e. $g_{\mathrm{left}} + g_{\mathrm{right}} = 1$, and this defines $x_J$.

## Sources

- S. D. Ryan, Z. McCarthy, M. Potomkin, "Motor Protein Transport Along Inhomogeneous Microtubules", Bulletin of Mathematical Biology 83 (2021), 9, <https://doi.org/10.1007/s11538-020-00838-4>. Published version of arXiv:2005.01955, cited next; locators there refer to the arXiv version.
- Shawn D. Ryan, Zachary McCarthy, Mykhailo Potomkin, "Motor protein transport along inhomogeneous microtubules", arXiv (2020). Theorem 1. <https://doi.org/10.48550/arXiv.2005.01955>
