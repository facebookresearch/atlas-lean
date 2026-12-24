# Outer solution and shock location for motor density on a microtubule

**Mean-field model.** On a microtubule $[0, \ell]$, the mean motor occupancy $\rho_\varepsilon(x) \in [0,1)$ of a totally asymmetric exclusion process with attachment rate $\Omega_A$, detachment rate $\Omega_D$ ($\Omega_A > \Omega_D$), motility $v(x)$ and lattice spacing $\varepsilon$ solves

$$\partial_x\Big[v(x)\Big(-\frac{\varepsilon}{2}\partial_x\rho_\varepsilon + \rho_\varepsilon(1 - \rho_\varepsilon)\Big)\Big] = \Omega_A - (\Omega_A + \Omega_D)\rho_\varepsilon, \qquad \rho_\varepsilon(0) = \alpha, \quad \rho_\varepsilon(\ell) = 1 - \beta,$$

with entry rate $\alpha$ and exit rate $\beta$. The **outer solution** is the pointwise limit $\rho_0 = \lim_{\varepsilon\to 0}\rho_\varepsilon$. For a homogeneous microtubule ($v \equiv v_0$) let $g(x; s, a)$ solve the reduced first-order problem

$$v_0(1 - 2g)\,\partial_x g = \Omega_A - (\Omega_A + \Omega_D) g, \qquad g(s; s, a) = a,$$

taking for $a = 1/2$ the branch with $g > 1/2$ for $x < s$. Starting from $a < 1/2$, the solution reaches density $1/2$ after the distance

$$x_a = v_0\frac{\Omega_A - \Omega_D}{(\Omega_A + \Omega_D)^2}\log\frac{\Omega_A - \Omega_D}{2(\Omega_A - a(\Omega_A + \Omega_D))} + v_0\frac{1 - 2a}{\Omega_A + \Omega_D}.$$

**Theorem (homogeneous microtubule).** The outer solution is

$$\rho_0(x) = \begin{cases} \alpha, & x = 0, \\ g(x; 0, \alpha), & 0 < x < \max\{0, x_J\}, \\ g(x; \ell, \max\{1/2,\ 1 - \beta\}), & \max\{0, x_J\} < x < \ell, \\ 1 - \beta, & x = \ell, \end{cases}$$

where $x_J = 0$ if $\alpha \ge 1/2$, and otherwise $x_J = \min\{x \ge 0 : g(x; 0, \alpha) + g(x; \ell, \max\{1/2, 1 - \beta\}) \le 1\}$ is the position of the shock (traffic jam). If $\alpha \ge 1/2$ or $\int_0^{1/2}\frac{v_0(1 - 2\rho)}{\Omega_A - (\Omega_A + \Omega_D)\rho}\, d\rho \le \ell$, then $\rho_0(\ell^-) = \max\{1/2, 1 - \beta\}$, and $\rho_0$ is continuous at $\ell$ when $\beta < 1/2$; otherwise a boundary layer forms at the exit.

Write (25) for the integral inequality

$$\int_0^{1/2}\frac{v_0(1 - 2\rho)}{\Omega_A - (\Omega_A + \Omega_D)\rho}\, d\rho \le \ell \qquad (25)$$

alone, the label the source's Corollary 1 attaches to it; the hypothesis of the last sentence is "$\alpha \ge 1/2$ or (25)" (it excludes low-density outer solutions). The disjunct $\alpha \ge 1/2$ concerns the entry value at the left end of the interval, so it is available only on an interval that starts at $x = 0$.

**Defective region.** Take $\ell = 1$ and let the motility jump at $x_0 \in (0,1)$ from $v_L$ to $v_R$ (with continuity of density and flux imposed at $x_0$ in the $\varepsilon$-problem). Let $g_L(x; s, a)$, $g_R(x; s, a)$ be the reduced solutions with $v_0 = v_L$, $v_0 = v_R$, and $\hat A_R = g_R(x_0; 1, \max\{1/2, 1 - \beta\})$.

- (Theorem 2) If $v_L > v_R$ and $\alpha \ge 1/2$ or (25) holds with $v_0 = v_L$, $\ell = x_0$, then $\rho_0$ has a jump at $x_0$, so a jam forms at the defect: $\rho_0(0) = \alpha$, $\rho_0 = g_L(\cdot; 0, \alpha)$ on $(0, \max\{0, x_J\})$, $\rho_0 = g_L(\cdot; x_0, A)$ on $(\max\{0, x_J\}, x_0]$, $\rho_0 = g_R(\cdot; 1, \max\{1/2, 1 - \beta\})$ on $(x_0, 1)$ and $\rho_0(1) = 1 - \beta$, where $A = \tfrac12 + \sqrt{\tfrac14 - J_R/v_L}$ with $J_R = v_R\hat A_R(1 - \hat A_R)$, and $x_J$ solves $g_L(x_J; 0, \alpha) + g_L(x_J; x_0, A) = 1$. (Theorem 2 of the source prints $A = (v_L + \sqrt{v_L^2 - 4J_R^2})/(2v_L)$; this page writes $A = \tfrac12 + \sqrt{\tfrac14 - J_R/v_L}$, the larger root $(v_L + \sqrt{v_L^2 - 4v_LJ_R})/(2v_L)$ of the flux continuity $v_LA(1 - A) = J_R$ that its proof imposes at $x_0$, which the printed $J_R^2$ does not solve.)
- (Theorem 3) If $v_R > v_L$, $\alpha \ge 1/2$ or (25) holds with $v_0 = v_L$, $\ell = x_0$, and the integral inequality (25) holds with $v_0 = v_R$, $\ell = 1 - x_0$ (on $(x_0, 1)$ the entry value is $\rho_0(x_0^+)$, which is $A$ in the first case below and $\hat A_R$ in the second, not $\alpha$, so the disjunct $\alpha \ge 1/2$ says nothing there), let $A = \tfrac12 - \sqrt{\tfrac14 - \tfrac{v_L}{4v_R}}$ if $v_R\hat A_R(1 - \hat A_R) > v_L/4$ and $A = \tfrac12 + \sqrt{\tfrac14 - \tfrac{v_R}{v_L}\hat A_R(1 - \hat A_R)}$ otherwise. In both cases $\rho_0(0) = \alpha$, $\rho_0 = g_L(\cdot; 0, \alpha)$ on $(0, \max\{0, x^{(L)}_J\})$ and $\rho_0(1) = 1 - \beta$. In the first case ($v_R\hat A_R(1 - \hat A_R) > v_L/4$, so $A < 1/2$), $\rho_0 = g_L(\cdot; x_0, 1/2)$ on $[\max\{0, x^{(L)}_J\}, x_0)$, $\rho_0 = g_R(\cdot; x_0, A)$ on $[x_0, x^{(R)}_J]$ and $\rho_0 = g_R(\cdot; 1, \max\{1/2, 1 - \beta\})$ on $(x^{(R)}_J, 1)$, where $g_L(x^{(L)}_J; 0, \alpha) + g_L(x^{(L)}_J; x_0, 1/2) = 1$ and $g_R(x^{(R)}_J; x_0, A) + g_R(x^{(R)}_J; 1, \max\{1/2, 1 - \beta\}) = 1$. In the second case ($v_R\hat A_R(1 - \hat A_R) \le v_L/4$, so $A \ge 1/2$), $\rho_0 = g_L(\cdot; x_0, A)$ on $[\max\{0, x^{(L)}_J\}, x_0]$ and $\rho_0 = g_R(\cdot; 1, \max\{1/2, 1 - \beta\})$ on $(x_0, 1)$, where $g_L(x^{(L)}_J; 0, \alpha) + g_L(x^{(L)}_J; x_0, A) = 1$; there is no $x^{(R)}_J$, $\rho_0(x_0) = A$, and the right limit at $x_0$ is $\hat A_R$. (The source's (41) prints the first case's form, with $\max\{A, 1/2\}$ and $\min\{A, 1/2\}$, for both cases; in the second case it would give $\rho_0(x_0) = \rho_0(x_0^+) = 1/2$, which contradicts the source's own definition $A := \rho_0(x_0)$ (its Section 2.4), its proof of that case ($A_R = \hat A_R$, $A = A_L$) and its Example 4 ($\alpha = 0.1$, $\beta = 0.05$, $v_L = 0.5$, $v_R = 1$, $x_0 = 0.5$, $\Omega_A = 0.8$, $\Omega_D = 0.2$: $\rho_0 = g_L(\cdot; 0.5, A)$ on $[x^{(L)}_J, 0.5]$ with $A \approx 0.703$ and $\rho_0 = g_R(\cdot; 1, 0.95)$ on $(0.5, 1]$). This page states the second case as the proof and Example 4 give it.)

## Expansion

Letting $\varepsilon \to 0$ removes the diffusion term, leaving a first-order equation that cannot meet both boundary values. Integrating the equation shows the flux $J = v\rho(1 - \rho) - \tfrac{\varepsilon v}{2}\rho'$ changes by $\int(\Omega_A - (\Omega_A + \Omega_D)\rho)$, so in the limit the left branch carries the entry condition and the right branch the exit condition. They are glued by an internal layer (a viscous shock of Burgers type) where the two branches have equal flux $\rho(1 - \rho)$, i.e. $g_{\mathrm{left}} + g_{\mathrm{right}} = 1$, which defines $x_J$. Boundary layers near the ends absorb mismatches, and the limit density at the exit saturates at $1/2$ (maximal current) when $\beta > 1/2$. At a motility drop, flux continuity with a smaller $v$ forces a density jump, which Monte Carlo simulations of the exclusion process confirm as motor accumulation at defective regions.

## Depends on

- [Steady transport on one segment](../is-steady-on.md)
- [Homogeneous outer density](../is-homogeneous-outer.md)
- [Steady transport across a defect](../is-defect-solution.md)
- [Anchored reduced branch](../is-reduced-branch.md)
- [Exclusion current](../flux.md)
- [Candidate defect traces](../interface-traces.md)

## Proof depends on

- [Boundary values of the pointwise limit](../endpoints.md)
- [Current balance on a reduced branch](../steady.md)
- [Maximal current](../maximal-current.md)
- [Complementary shock densities](../shock-iff.md)
- [Roots of the flux equation](../flux-eq-iff.md)
- [Motility drop](../interface-drop.md)
- [Capacity-limited interface](../interface-over-capacity.md)
- [Interface retaining the exit branch](../interface-within-capacity.md)
- Existence and continuation of the reduced branches and the distance to half density.
- The vanishing-spacing limit, shock selection and boundary layers on a homogeneous segment.
- Selection of the one-sided traces and the interface value at a motility jump.

## Sources

- S. D. Ryan, Z. McCarthy, M. Potomkin, "Motor Protein Transport Along Inhomogeneous Microtubules", Bulletin of Mathematical Biology 83 (2021), 9, <https://doi.org/10.1007/s11538-020-00838-4>. Published version of arXiv:2005.01955, cited next; locators there refer to the arXiv version.
- Shawn D. Ryan, Zachary McCarthy, Mykhailo Potomkin, "Motor protein transport along inhomogeneous microtubules", arXiv (2020). Section 2, Theorem 1, Corollary 1, Theorems 2 and 3, Appendix A. <https://doi.org/10.48550/arXiv.2005.01955>
