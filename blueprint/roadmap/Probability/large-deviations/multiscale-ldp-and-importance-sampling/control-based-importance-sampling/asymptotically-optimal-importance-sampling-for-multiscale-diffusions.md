# Asymptotically optimal importance sampling for multiscale diffusions

For locally periodic multiscale small-noise diffusions, combining a macroscopic HJB subsolution $\bar{U}(t, x)$ with the fast-scale cell corrector $\chi(x, y)$ (Regime 1) or the ergodic Bellman corrector (Regime 2) produces provably asymptotically optimal importance sampling schemes.

Consider the locally periodic multiscale small-noise diffusion $dX^\varepsilon_t = [\frac{\varepsilon}{\delta} b(X^\varepsilon_t, X^\varepsilon_t/\delta) + c(X^\varepsilon_t, X^\varepsilon_t/\delta)]\,dt + \sqrt{\varepsilon}\,\sigma(X^\varepsilon_t, X^\varepsilon_t/\delta)\,dW_t$ on $\mathbb{R}^d$ ($X^\varepsilon_0 = x_0$, fast phase $Y^\varepsilon_t = X^\varepsilon_t/\delta \bmod \mathbb{Z}^d \in \mathbb{T}^d$) under the Dupuis–Spiliopoulos Regime 1 ($\varepsilon/\delta \to \infty$) or Regime 2 ($\varepsilon/\delta \to \gamma \in (0, \infty)$) hypotheses, and let $\theta(\varepsilon) = \mathbb{E}[\exp(-g(X^\varepsilon_T)/\varepsilon)]$ have large-deviation decay rate $\rho_i := \lim_{\varepsilon \downarrow 0} (-\varepsilon \log \theta(\varepsilon)) \in (0, \infty)$.

**Theorem (Dupuis–Spiliopoulos–Wang multiscale importance sampling).** Let $\bar{U} \in C^{1,2}([0, T] \times \mathbb{R}^d)$ be a smooth subsolution of the effective macroscopic HJB equation $\partial_t \bar{U} - H_i(x, -\nabla_x \bar{U}) \ge 0$, $\bar{U}(T, x) \le g(x)$, where $H_i$ is the Legendre transform of the local rate function $L_i$ ($i \in \{1, 2\}$):

1. In **Regime 1** ($\varepsilon/\delta \to \infty$), let $\chi : \mathbb{R}^d \times \mathbb{T}^d \to \mathbb{R}^d$ be the periodic cell corrector solving $\mathcal{L}_x^1 \chi = -b$ with row-wise $d \times d$ Jacobian $(\nabla_y \chi)_{jk} = \partial_{y_k} \chi_j$, and define the cell-corrected feedback control

$$
v^*(t, x, y) := -\sigma(x, y)^\top \bigl(I_d + \nabla_y \chi(x, y)\bigr)^\top \nabla_x \bar{U}(t, x).
$$

2. In **Regime 2** ($\varepsilon/\delta \to \gamma \in (0, \infty)$), let $\psi(x, y; p)$ solve the periodic cell ergodic Bellman equation at $p = -\nabla_x \bar{U}(t, x)$, and define $v^*(t, x, y) := \sigma(x, y)^\top\bigl(-\nabla_x \bar{U}(t, x) + \nabla_y \psi(x, y; -\nabla_x \bar{U}(t, x))\bigr)$.

Then the importance sampling estimator $\hat{\theta}^\varepsilon$ driven by $v^*(t, \bar{X}^\varepsilon_t, \bar{X}^\varepsilon_t/\delta)$ satisfies $\liminf_{\varepsilon \downarrow 0} (-\varepsilon \log \bar{\mathbb{E}}^\varepsilon[(\hat{\theta}^\varepsilon)^2]) \ge \bar{U}(0, x_0) + \rho_i$, and is **asymptotically optimal** (decay rate $2\rho_i$) whenever $\bar{U}(0, x_0) = \rho_i$. Ignoring the fast corrector (using $-\sigma^\top \nabla_x \bar{U}$ alone) generally loses asymptotic optimality.

## Depends on

- [Performance guarantee and asymptotic optimality of subsolution importance sampling](asymptotic-optimality-of-subsolution-importance-sampling.md)
- [Dupuis–Spiliopoulos large deviation principle for multiscale diffusions](../multiscale-and-interacting-particle-ldp/dupuis-spiliopoulos-multiscale-ldp.md)

## Proof depends on

- [Performance guarantee and asymptotic optimality of subsolution importance sampling](asymptotic-optimality-of-subsolution-importance-sampling.md)
- [Dupuis–Spiliopoulos large deviation principle for multiscale diffusions](../multiscale-and-interacting-particle-ldp/dupuis-spiliopoulos-multiscale-ldp.md)

## Expansion

Decompose the Dupuis–Spiliopoulos–Wang multiscale importance sampling theorem into four sub-steps:
1. **Multiscale second-moment Boué–Dupuis representation:** write $-\varepsilon \log \bar{\mathbb{E}}^\varepsilon[(\hat{\theta}^\varepsilon)^2]$ as a controlled multiscale stochastic differential game with fast-scale occupation measures (Section 3).
2. **Regime 1 corrector-perturbed subsolution:** construct the two-scale perturbation $\bar{U}^\varepsilon(t, x, y) = \bar{U}(t, x) + \delta \chi(x, y) \cdot \nabla_x \bar{U}(t, x)$ and verify cancellation of the $O(\varepsilon/\delta)$ drift terms via Itô's formula (Section 4).
3. **Regime 2 ergodic Bellman corrector:** use the periodic cell Bellman solution $\psi(x, y; -\nabla_x \bar{U}(t, x))$ to prove the subsolution inequality at the prelimit level for $\varepsilon/\delta \to \gamma \in (0, \infty)$ (Section 5).
4. **Failure of naive homogenized tilting without corrector:** verify by explicit 1D periodic-potential calculation that omitting the corrector $(I_d + \nabla_y \chi)^\top$ yields strictly suboptimal variance decay (Section 6).

## Sources

- P. Dupuis, K. Spiliopoulos, and H. Wang, *Importance sampling for multiscale diffusions*, Multiscale Model. Simul. 10 (2012), 1–27, Theorems 4.2 and 5.2, [SIAM](https://doi.org/10.1137/110842545).
- P. Dupuis and K. Spiliopoulos, *Large deviations for multiscale diffusion via weak convergence methods*, Stochastic Process. Appl. 122 (2012), 1947–1987, Sections 5–6, [Elsevier](https://doi.org/10.1016/j.spa.2011.12.006).
