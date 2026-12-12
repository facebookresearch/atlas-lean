# Brunet–Derrida and Mueller–Mytnik–Quastel noisy Fisher–KPP velocity shift

This node covers the Brunet–Derrida conjecture (1997, 2006) proved rigorously by C. Mueller, L. Mytnik, and J. Quastel (2011) on the effect of demographic/genetic-drift noise on traveling-wave propagation speeds in population genetics and ecology. Consider the stochastic Fisher–KPP SPDE on $\mathbb{R}$ with Wright–Fisher noise of intensity $\varepsilon = N^{-1/2} > 0$:

$$
\partial_t u = \frac{1}{2}\,\partial_{xx} u + u(1 - u) + \varepsilon\sqrt{u(1 - u)}\,\dot{W}(t, x),
$$

where $\dot{W}$ is space-time white noise. Whereas the deterministic equation ($\varepsilon = 0$) has minimal front speed $v_0 = \sqrt{2}$ (or $2$ under $\partial_{xx}$ normalization), Mueller, Mytnik, and Quastel proved that for small $\varepsilon > 0$ the asymptotic wave speed $v(\varepsilon)$ exists almost surely and exhibits the universal non-analytic logarithmic slowdown predicted by Brunet and Derrida:

$$
v(\varepsilon) = v_0 - \frac{\pi^2}{\sqrt{2}\,(\log \varepsilon^{-2})^2} + o\!\left((\log \varepsilon^{-2})^{-2}\right)
$$

(under $\partial_t u = \partial_{xx} u + u(1-u)$, $v(N) = 2 - \pi^2 / (\log N)^2 + o((\log N)^{-2})$).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Martingale-problem well-posedness and compact-interface front-position definition for the stochastic Fisher–KPP SPDE with Wright–Fisher noise $\varepsilon\sqrt{u(1-u)}\,\dot{W}$.
2. Cutoff PDE approximation ($u(1-u) 1_{u > \varepsilon^2}$) and exact asymptotic expansion of the deterministic cutoff speed $v_0 - c / (\log \varepsilon^{-2})^2$.
3. Upper and lower stochastic comparison barriers (Mueller–Mytnik–Quastel) proving the exact $\pi^2 / (\log N)^2$ velocity shift as $\varepsilon \to 0^+$.

## Sources

- C. Mueller, L. Mytnik, and J. Quastel, "Effect of noise on front propagation in reaction-diffusion equations of KPP type", *Inventiones Mathematicae* 184 (2011), 405–453.
- É. Brunet and B. Derrida, "Shift in the velocity of a front due to a cutoff", *Physical Review E* 56 (1997), 2597–2604.
