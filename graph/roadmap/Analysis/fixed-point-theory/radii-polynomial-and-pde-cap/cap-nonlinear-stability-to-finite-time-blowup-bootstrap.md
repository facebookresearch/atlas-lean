# Dynamic-rescaling nonlinear stability and blow-up theorem for the Hou–Luo model

In the dynamic rescaling formulation of the one-dimensional Hou–Luo model around a computer-assisted approximate self-similar profile, weighted $L^2$ and $H^1$ stability traps small perturbations globally in rescaled time, yielding exponential convergence to a unique self-similar profile and finite-time blow-up in physical time.

**Theorem (Chen–Hou–Huang, Theorem 2).** Consider the dynamically rescaled Hou–Luo equations

$$
\omega_\tau + (c_l x + u)\omega_x = c_\omega \omega + \theta_x, \qquad \theta_\tau + (c_l x + u)\theta_x = c_\theta \theta, \qquad u_x = H\omega, \qquad c_\theta = c_l + 2 c_\omega,
$$

linked to physical solutions by $\omega(x, \tau) = C_\omega(\tau) \omega_{\mathrm{phy}}(C_l(\tau) x, t(\tau))$ and $\theta(x, \tau) = C_\theta(\tau) \theta_{\mathrm{phy}}(C_l(\tau) x, t(\tau))$ with $t(\tau) = \int_0^\tau C_\omega(s) \, ds$, $C_\omega(\tau) = \exp(\int_0^\tau c_\omega(s) \, ds)$, $C_l(\tau) = \exp(-\int_0^\tau c_l(s) \, ds)$, and $C_\theta(\tau) = \exp(\int_0^\tau c_\theta(s) \, ds)$, under the normalization conditions pinning $\theta_{xx}(\tau, 0)$ and $\omega_x(\tau, 0)$ (Eq. (2.3)). Let $(\bar{\theta}, \bar{\omega}, \bar{c}_l, \bar{c}_\omega)$ be the computer-assisted approximate self-similar profile of Section 4, let $E(f, g)$ be the singular-weight energy norm of Eq. (2.6), and set $E_* := 2.5 \times 10^{-5}$. For odd initial data $(\theta_{0,x}, \omega_0)$ with $\theta_0(0) = 0$ satisfying $E(\theta_{0,x} - \bar{\theta}_x, \omega_0 - \bar{\omega}) \le E_*$:

1. **Global-in-rescaled-time trapping:** $E(\theta_x(\tau) - \bar{\theta}_x, \omega(\tau) - \bar{\omega}) \le E_*$ for all $\tau \ge 0$.
2. **Exponential convergence and uniqueness of the self-similar profile:** The solution $(\theta(\tau), \omega(\tau), c_l(\tau), c_\omega(\tau))$ converges to a steady state $(\theta_\infty, \omega_\infty, c_{l,\infty}, c_{\omega,\infty})$ of the rescaled equations exponentially fast: $\|(\theta_x(\tau) - \theta_{\infty,x}) \psi^{1/2}\|_2 + \|(\omega(\tau) - \omega_\infty) \varphi^{1/2}\|_2 + |c_l(\tau) - c_{l,\infty}| + |c_\omega(\tau) - c_{\omega,\infty}| \le C e^{-\kappa_2 \tau}$ for some $\kappa_2 > 0$ and $C > 0$, where $\psi$ and $\varphi$ are the singular weights of Eq. (3.8) and the norms are those of $L^2(\mathbb{R}_+)$. The limit satisfies $E(\theta_{x,\infty} - \bar{\theta}_x, \omega_\infty - \bar{\omega}) \le E_*$ and is the unique steady state with $E(\theta_x - \bar{\theta}_x, \omega - \bar{\omega}) \le E_*$ satisfying the normalization conditions (2.3), $\theta(0) = 0$, and the odd symmetry of $\theta_x$ and $\omega$.
3. **Verified scaling ratio and Hölder regularity:** Setting $\gamma := (c_{l,\infty} + 2 c_{\omega,\infty}) / c_{l,\infty}$, the scaling ratio satisfies $|c_{l,\infty}/|c_{\omega,\infty}| - 2.99870| \le 6 \times 10^{-5}$, with $\theta_\infty \in C^\gamma$ and $\sup_{\tau \ge 0} \|\theta(\tau)\|_{C^\gamma} \lesssim 1$.
4. **Finite-time physical blow-up:** The physical solution blows up at a finite time $T < \infty$ with $\|\theta_{\mathrm{phy}}(t)\|_{C^\beta} \gtrsim (T - t)^{-\delta}$ for every $\beta \in (\gamma, 1]$, where $\delta := \frac{2(\beta - \gamma)}{1 - \gamma} > 0$, while if $\theta_{0,x} |x|^{1-\gamma} \in L^\infty$ then $\sup_{t \in [0, T)} \|\theta_{\mathrm{phy}}(t)\|_{C^\gamma} \lesssim 1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

A complete expansion splits Theorem 2 into: (1) construction and interval-arithmetic residual verification of the semi-analytic plus spline approximate profile $(\bar{\theta}, \bar{\omega})$ (Section 4); (2) singular-weight $L^2$ linear stability estimates for the linearized rescaled operator via sharp Hilbert-transform commutator and nonlocal cancellation bounds (Section 3, including the verified constant $C_{\mathrm{opt}} < 0.9930 < 1$); (3) weighted $H^1$ ($D_x = x\partial_x$) nonlinear stability estimates closing the bootstrap barrier at $E_* = 2.5 \times 10^{-5}$ (Section 5.1–5.2); and (4) time-differentiation and difference-energy contraction proving exponential convergence, uniqueness of the self-similar profile, and finite-time physical blow-up (Sections 5.3–5.4).

## Sources

- J. Chen, T. Y. Hou, and D. Huang, *Asymptotically self-similar blowup of the Hou–Luo model for the 3D Euler equations*, Ann. PDE 8 (2022), Article 24, Sections 2.1–2.2, Theorem 2, and Sections 3.13, 5.4, [DOI:10.1007/s40818-022-00140-7](https://doi.org/10.1007/s40818-022-00140-7) (author copy: [arXiv:2106.05422](https://arxiv.org/abs/2106.05422)).
