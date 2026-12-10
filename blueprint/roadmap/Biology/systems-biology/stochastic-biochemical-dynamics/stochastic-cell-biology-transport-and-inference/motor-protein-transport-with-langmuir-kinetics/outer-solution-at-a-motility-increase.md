# Outer solution at a motility increase

This page concerns the limiting mean-field motor density on a microtubule whose motility increases at one point. It asks what the density profile looks like on both sides of that point and where the traffic jams on either side sit.

**Mean-field model with an inhomogeneous microtubule.** On a microtubule $[0, 1]$, the mean motor occupancy $\rho_\varepsilon(x) \in [0,1)$ of a totally asymmetric exclusion process with attachment rate $\Omega_A$, detachment rate $\Omega_D$ ($\Omega_A > \Omega_D$), motility $v(x)$ and lattice spacing $\varepsilon$ solves

$$\partial_x\Big[v(x)\Big(-\frac{\varepsilon}{2}\partial_x\rho_\varepsilon + \rho_\varepsilon(1 - \rho_\varepsilon)\Big)\Big] = \Omega_A - (\Omega_A + \Omega_D)\rho_\varepsilon, \qquad \rho_\varepsilon(0) = \alpha, \quad \rho_\varepsilon(1) = 1 - \beta,$$

with entry rate $\alpha$ and exit rate $\beta$. The motility jumps at $x_0 \in (0,1)$ from $v_L$ (on $[0, x_0]$) to $v_R$ (on $(x_0, 1]$). The $\varepsilon$-problem imposes continuity at $x_0$ of the density $\rho_\varepsilon$ and of the flux $J_\varepsilon = v\big(-\tfrac{\varepsilon}{2}\rho_\varepsilon' + \rho_\varepsilon(1 - \rho_\varepsilon)\big)$. The **outer solution** is the pointwise limit $\rho_0 = \lim_{\varepsilon\to 0}\rho_\varepsilon$ on $[0, 1]$, and $\rho_0(x_0^+)$ denotes its limit as $x \to x_0$ from the right. Let $g_L(x; s, a)$ and $g_R(x; s, a)$ solve the reduced first-order problems

$$v_L(1 - 2g_L)\,\partial_x g_L = \Omega_A - (\Omega_A + \Omega_D) g_L, \quad g_L(s; s, a) = a, \qquad v_R(1 - 2g_R)\,\partial_x g_R = \Omega_A - (\Omega_A + \Omega_D) g_R, \quad g_R(s; s, a) = a,$$

taking for $a = 1/2$ the branch with values above $1/2$ for $x < s$, and let $\hat A_R = g_R(x_0; 1, \max\{1/2, 1 - \beta\})$.

**Theorem.** Assume $v_R > v_L$, that ($\alpha \ge 1/2$ or $\int_0^{1/2}\frac{v_L(1 - 2\rho)}{\Omega_A - (\Omega_A + \Omega_D)\rho}\, d\rho \le x_0$), and that $\int_0^{1/2}\frac{v_R(1 - 2\rho)}{\Omega_A - (\Omega_A + \Omega_D)\rho}\, d\rho \le 1 - x_0$. Let $A = \tfrac12 - \sqrt{\tfrac14 - \tfrac{v_L}{4v_R}}$ if $v_R\hat A_R(1 - \hat A_R) > v_L/4$ and $A = \tfrac12 + \sqrt{\tfrac14 - \tfrac{v_R}{v_L}\hat A_R(1 - \hat A_R)}$ otherwise. In both cases $\rho_0(0) = \alpha$, $\rho_0 = g_L(\cdot; 0, \alpha)$ on $(0, \max\{0, x^{(L)}_J\})$ and $\rho_0(1) = 1 - \beta$. Here $x^{(L)}_J = 0$ if $\alpha \ge 1/2$. Otherwise $x^{(L)}_J$ is the least $x \in [0, x_0]$ with $g_L(x; 0, \alpha) + g_L(x; x_0, B) \ge 1$, where $B = 1/2$ in the first case and $B = A$ in the second ($x^{(L)}_J = x_0$ if there is none). When $x^{(L)}_J > 0$, that sum equals $1$ at $x^{(L)}_J$. In the first case ($v_R\hat A_R(1 - \hat A_R) > v_L/4$, so $A < 1/2$), $\rho_0 = g_L(\cdot; x_0, 1/2)$ on $(\max\{0, x^{(L)}_J\}, x_0)$, $\rho_0 = g_R(\cdot; x_0, A)$ on $[x_0, x^{(R)}_J]$ and $\rho_0 = g_R(\cdot; 1, \max\{1/2, 1 - \beta\})$ on $(x^{(R)}_J, 1)$, where $g_R(x^{(R)}_J; x_0, A) + g_R(x^{(R)}_J; 1, \max\{1/2, 1 - \beta\}) = 1$. In the second case ($v_R\hat A_R(1 - \hat A_R) \le v_L/4$, so $A \ge 1/2$), $\rho_0 = g_L(\cdot; x_0, A)$ on $(\max\{0, x^{(L)}_J\}, x_0]$ and $\rho_0 = g_R(\cdot; 1, \max\{1/2, 1 - \beta\})$ on $(x_0, 1)$. In that case there is no $x^{(R)}_J$, $\rho_0(x_0) = A$, and the right limit at $x_0$ is $\hat A_R$.

On $(x_0, 1)$ the entry value is $\rho_0(x_0^+)$, which is $A$ in the first case and $\hat A_R$ in the second, not $\alpha$. The disjunct $\alpha \ge 1/2$ therefore says nothing there, and only the integral inequality is assumed on that interval.

The source's (41) prints the first case's form, with $\max\{A, 1/2\}$ and $\min\{A, 1/2\}$, for both cases. In the second case it would give $\rho_0(x_0) = \rho_0(x_0^+) = 1/2$. That contradicts the source's own definition $A := \rho_0(x_0)$ (its Section 2.4) and its proof of that case ($A_R = \hat A_R$, $A = A_L$). It also contradicts its Example 4 ($\alpha = 0.1$, $\beta = 0.05$, $v_L = 0.5$, $v_R = 1$, $x_0 = 0.5$, $\Omega_A = 0.8$, $\Omega_D = 0.2$: $\rho_0 = g_L(\cdot; 0.5, A)$ on $[x^{(L)}_J, 0.5]$ with $A \approx 0.703$ and $\rho_0 = g_R(\cdot; 1, 0.95)$ on $(0.5, 1]$). This page states the second case as the proof and Example 4 give it.

Theorem 3 of the source also imposes the left flux-matching equation in every case and closes the high-density intervals at $\max\{0, x^{(L)}_J\}$. When $x^{(L)}_J = 0$, for instance when $\alpha \ge 1/2$, that equation can have no root, and a closed interval would assign at $x = 0$ a value other than $\alpha$. This page locates $x^{(L)}_J$ as the homogeneous construction (Theorem 1) that the proof invokes does, and it leaves $x = 0$ to $\rho_0(0) = \alpha$.

## Sources

- S. D. Ryan, Z. McCarthy, M. Potomkin, "Motor Protein Transport Along Inhomogeneous Microtubules", Bulletin of Mathematical Biology 83 (2021), 9, <https://doi.org/10.1007/s11538-020-00838-4>. Published version of arXiv:2005.01955, cited next; locators there refer to the arXiv version.
- Shawn D. Ryan, Zachary McCarthy, Mykhailo Potomkin, "Motor protein transport along inhomogeneous microtubules", arXiv (2020). Theorem 3. <https://doi.org/10.48550/arXiv.2005.01955>
