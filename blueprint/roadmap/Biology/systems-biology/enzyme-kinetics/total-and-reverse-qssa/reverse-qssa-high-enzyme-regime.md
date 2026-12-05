# Reverse quasi-steady-state reduction in the enzyme-excess regime

When enzyme is in large excess over substrate and dissociation constants ($e_0 \gg s_0 + K_M$), free substrate $s$ becomes the fast variable equilibrating to the substrate nullcline $s_{\mathrm{rQSS}}(c) = K_S c / (e_0 - c)$, reducing slow turnover to first-order exponential decay of the complex.

**Setting.** Consider the Michaelis–Menten ODEs $\dot{s} = -k_1(e_0 - c)s + k_{-1} c$ and $\dot{c} = k_1(e_0 - c)s - (k_{-1} + k_2)c$ with $k_1, k_2, e_0, s_0 > 0$, $k_{-1} \ge 0$, dissociation constant $K_S = k_{-1}/k_1 \ge 0$, and initial data $(s(0), c(0)) = (s_0, 0)$. Define the fast binding timescale $t_s = (k_1 e_0)^{-1}$, slow catalytic timescale $t_p = k_2^{-1}$, and dimensionless ratio $\varepsilon_r = t_s / t_p = K_c / e_0$ where $K_c = k_2 / k_1$.

**Theorem (Reverse QSSA reduction).** Assume $s_0 < e_0$ and rescale slow time $\tau = k_2 t$, $\tilde{s} = s / s_0$, $\tilde{c} = c / s_0$, and total-substrate slow variable $w = \tilde{s} + \tilde{c}$ (obeying $dw / d\tau = -(w - \tilde{s})$), with $\sigma = s_0 / e_0 \in (0, 1)$ and $\kappa_S = K_S / e_0 \ge 0$. Then the fast–slow equations are

$$\varepsilon_r \frac{d\tilde{s}}{d\tau} = -(1 - \sigma \tilde{c})\,\tilde{s} + \kappa_S\, \tilde{c}, \qquad \frac{d\tilde{c}}{d\tau} = -\tilde{c} - \frac{d\tilde{s}}{d\tau}.$$

In the simultaneous singular limit $\varepsilon_r \to 0^+$ and $\kappa_S \to 0^+$ (equivalently $K_M / e_0 = \kappa_S + \varepsilon_r \to 0^+$ at fixed $\sigma \in (0, 1)$; in particular whenever $\kappa_S = O(\varepsilon_r)$ as $\varepsilon_r \to 0^+$):

1. During the fast binding layer of duration $O(t_s)$, $\tilde{s} + \tilde{c}$ remains close to $1$ and free substrate is rapidly sequestered into complex, approaching the critical manifold $\tilde{s} = 0$ at the landing point $(\tilde{s}, \tilde{c}) = (0, 1)$ (i.e. $c \to s_0$).
2. On every compact slow-time window $[\tau_1, \tau_2] \subset (0, \infty)$, the full solution converges uniformly to the reduced exponential decay:

$$\lim_{K_M / e_0 \to 0^+} \sup_{\tau \in [\tau_1, \tau_2]} \Bigl(\bigl|\tilde{c}(\tau) - e^{-\tau}\bigr| + \bigl|\tilde{s}(\tau)\bigr|\Bigr) = 0,$$

giving $c(t) \approx s_0 e^{-k_2 t}$ and product accumulation $p(t) \approx s_0(1 - e^{-k_2 t})$ on the catalytic timescale $t_p = k_2^{-1}$. (If instead $\kappa_S > 0$ stays fixed as $\varepsilon_r \to 0^+$, the slow manifold is $h(\tilde{c}) = \kappa_S \tilde{c} / (1 - \sigma \tilde{c})$ and the reduced ODE becomes $(1 + h'(\tilde{c}))\, d\tilde{c} / d\tau = -\tilde{c}$.)

## Depends on

- [Total-substrate reformulation of Michaelis–Menten kinetics](total-substrate-michaelis-menten-system.md)
- [Tikhonov and Anosov theorems for quasi-steady-state reduction](../speed-coefficient-model-reduction/tikhonov-and-anosov-theorems-for-quasi-steady-state-reduction.md)

## Proof depends on

- [Tikhonov and Anosov theorems for quasi-steady-state reduction](../speed-coefficient-model-reduction/tikhonov-and-anosov-theorems-for-quasi-steady-state-reduction.md)
- [Total-substrate reformulation of Michaelis–Menten kinetics](total-substrate-michaelis-menten-system.md)

## Sources

- L. A. Segel and M. Slemrod, "The Quasi-Steady-State Assumption: A Case Study in Perturbation", *SIAM Review* 31(3) (1989), 446–477, Sec. 6 (reverse quasi-steady-state assumption). <https://doi.org/10.1137/1031091>
- S. Schnell and P. K. Maini, "Enzyme Kinetics at High Enzyme Concentration", *Bulletin of Mathematical Biology* 62(3) (2000), 483–499, Secs. 2–3. <https://doi.org/10.1006/bulm.1999.0163>
