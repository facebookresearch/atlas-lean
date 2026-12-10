# Exit value of the homogeneous outer solution

This page concerns the value that the limiting mean-field motor density on a homogeneous microtubule takes just before the exit end. It also asks when that value matches the exit boundary condition.

**Mean-field model.** On a microtubule $[0, \ell]$, the mean motor occupancy $\rho_\varepsilon(x) \in [0,1)$ of a totally asymmetric exclusion process with attachment rate $\Omega_A$, detachment rate $\Omega_D$ ($\Omega_A > \Omega_D$), constant motility $v(x) \equiv v_0$ (a homogeneous microtubule) and lattice spacing $\varepsilon$ solves

$$v_0\,\partial_x\Big(-\frac{\varepsilon}{2}\partial_x\rho_\varepsilon + \rho_\varepsilon(1 - \rho_\varepsilon)\Big) = \Omega_A - (\Omega_A + \Omega_D)\rho_\varepsilon, \qquad \rho_\varepsilon(0) = \alpha, \quad \rho_\varepsilon(\ell) = 1 - \beta,$$

with entry rate $\alpha$ and exit rate $\beta$. The **outer solution** is the pointwise limit $\rho_0 = \lim_{\varepsilon\to 0}\rho_\varepsilon$ on $[0, \ell]$, so $\rho_0(0) = \alpha$ and $\rho_0(\ell) = 1 - \beta$. The notation $\rho_0(\ell^-)$ denotes its limit as $x \to \ell$ from the left. The integral inequality in the hypothesis below excludes low-density outer solutions, those with $\rho_0 < 1/2$ on all of $[0, \ell)$. The disjunct $\alpha \ge 1/2$ concerns the entry value at the left end of the interval, so it is available only on an interval that starts at $x = 0$.

**Proposition.** If $\alpha \ge 1/2$ or $\int_0^{1/2}\frac{v_0(1 - 2\rho)}{\Omega_A - (\Omega_A + \Omega_D)\rho}\, d\rho \le \ell$, then $\rho_0(\ell^-) = \max\{1/2, 1 - \beta\}$, and $\rho_0$ is continuous at $\ell$ when $\beta < 1/2$. In particular, under this hypothesis and with $\beta > 1/2$, the left limit $\rho_0(\ell^-) = 1/2$ differs from $\rho_0(\ell) = 1 - \beta$, so $\rho_0$ is discontinuous at $\ell$ and a boundary layer forms at the exit.

## Expansion

Boundary layers near the ends absorb mismatches, and the limit density at the exit saturates at $1/2$ (maximal current) when $\beta > 1/2$.

## Sources

- S. D. Ryan, Z. McCarthy, M. Potomkin, "Motor Protein Transport Along Inhomogeneous Microtubules", Bulletin of Mathematical Biology 83 (2021), 9, <https://doi.org/10.1007/s11538-020-00838-4>. Published version of arXiv:2005.01955, cited next; locators there refer to the arXiv version.
- Shawn D. Ryan, Zachary McCarthy, Mykhailo Potomkin, "Motor protein transport along inhomogeneous microtubules", arXiv (2020). Corollary 1. <https://doi.org/10.48550/arXiv.2005.01955>
