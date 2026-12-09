# Outer solution with a jam at a motility drop

This page concerns the limiting mean-field motor density on a microtubule with a defective region, where the motility drops at one point. It asks what the density profile looks like on both sides of that point and where the traffic jam sits.

**Mean-field model with a defective region.** On a microtubule $[0, 1]$, the mean motor occupancy $\rho_\varepsilon(x) \in [0,1)$ of a totally asymmetric exclusion process with attachment rate $\Omega_A$, detachment rate $\Omega_D$ ($\Omega_A > \Omega_D$), motility $v(x)$ and lattice spacing $\varepsilon$ solves

$$\partial_x\Big[v(x)\Big(-\frac{\varepsilon}{2}\partial_x\rho_\varepsilon + \rho_\varepsilon(1 - \rho_\varepsilon)\Big)\Big] = \Omega_A - (\Omega_A + \Omega_D)\rho_\varepsilon, \qquad \rho_\varepsilon(0) = \alpha, \quad \rho_\varepsilon(1) = 1 - \beta,$$

with entry rate $\alpha$ and exit rate $\beta$. The motility jumps at $x_0 \in (0,1)$ from $v_L$ (on $[0, x_0]$) to $v_R$ (on $(x_0, 1]$). The $\varepsilon$-problem imposes continuity at $x_0$ of the density $\rho_\varepsilon$ and of the flux $J_\varepsilon = v\big(-\tfrac{\varepsilon}{2}\rho_\varepsilon' + \rho_\varepsilon(1 - \rho_\varepsilon)\big)$. The **outer solution** is the pointwise limit $\rho_0 = \lim_{\varepsilon\to 0}\rho_\varepsilon$ on $[0, 1]$. Let $g_L(x; s, a)$ and $g_R(x; s, a)$ solve the reduced first-order problems

$$v_L(1 - 2g_L)\,\partial_x g_L = \Omega_A - (\Omega_A + \Omega_D) g_L, \quad g_L(s; s, a) = a, \qquad v_R(1 - 2g_R)\,\partial_x g_R = \Omega_A - (\Omega_A + \Omega_D) g_R, \quad g_R(s; s, a) = a,$$

taking for $a = 1/2$ the branch with values above $1/2$ for $x < s$, and let $\hat A_R = g_R(x_0; 1, \max\{1/2, 1 - \beta\})$.

**Theorem.** If $v_L > v_R$, and $\alpha \ge 1/2$ or $\int_0^{1/2}\frac{v_L(1 - 2\rho)}{\Omega_A - (\Omega_A + \Omega_D)\rho}\, d\rho \le x_0$, then $\rho_0$ has a jump at $x_0$, so a jam forms at the defect: $\rho_0(0) = \alpha$, $\rho_0 = g_L(\cdot; 0, \alpha)$ on $(0, \max\{0, x_J\})$, $\rho_0 = g_L(\cdot; x_0, A)$ on $(\max\{0, x_J\}, x_0]$, $\rho_0 = g_R(\cdot; 1, \max\{1/2, 1 - \beta\})$ on $(x_0, 1)$ and $\rho_0(1) = 1 - \beta$. Here $A = \tfrac12 + \sqrt{\tfrac14 - J_R/v_L}$ with $J_R = v_R\hat A_R(1 - \hat A_R)$. The location $x_J = 0$ if $\alpha \ge 1/2$; otherwise $x_J$ is the least $x \in [0, x_0]$ with $g_L(x; 0, \alpha) + g_L(x; x_0, A) \ge 1$ ($x_J = x_0$ if there is none). When $x_J > 0$, an interior jam sits at $x_J$, where $g_L(x_J; 0, \alpha) + g_L(x_J; x_0, A) = 1$.

Theorem 2 of the source prints $A = (v_L + \sqrt{v_L^2 - 4J_R^2})/(2v_L)$. This page writes $A = \tfrac12 + \sqrt{\tfrac14 - J_R/v_L}$, the larger root $(v_L + \sqrt{v_L^2 - 4v_LJ_R})/(2v_L)$ of the flux continuity $v_LA(1 - A) = J_R$ that its proof imposes at $x_0$, which the printed $J_R^2$ does not solve. The theorem also imposes $g_L(x_J; 0, \alpha) + g_L(x_J; x_0, A) = 1$ in every case. That equation can have no root, for instance when $\alpha \ge 1/2$, because both branches then stay above $1/2$. This page locates $x_J$ as the homogeneous construction (Theorem 1) that the proof invokes does.

## Expansion

At a motility drop, flux continuity with a smaller $v$ forces a density jump, which Monte Carlo simulations of the exclusion process confirm as motor accumulation at defective regions.

## Sources

- S. D. Ryan, Z. McCarthy, M. Potomkin, "Motor Protein Transport Along Inhomogeneous Microtubules", Bulletin of Mathematical Biology 83 (2021), 9, <https://doi.org/10.1007/s11538-020-00838-4>. Published version of arXiv:2005.01955, cited next; locators there refer to the arXiv version.
- Shawn D. Ryan, Zachary McCarthy, Mykhailo Potomkin, "Motor protein transport along inhomogeneous microtubules", arXiv (2020). Theorem 2. <https://doi.org/10.48550/arXiv.2005.01955>
