# Kirschner-Panetta theorem on tumour-immune dynamics under interleukin-2 and adoptive cellular immunotherapy

In the effector–tumour–IL-2 immunotherapy model, the tumour-free equilibrium is linearly asymptotically stable when the effector kill rate $aE^*/g_2$ exceeds the tumour growth rate $r_2$, and unstable when it is smaller.

Let $E, T, I \ge 0$ be effector cells, tumour cells and IL-2 with $\dot E = cT - \mu_2E + \frac{p_1EI}{g_1 + I} + s_1$, $\dot T = r_2T(1 - bT) - \frac{aET}{g_2 + T}$, $\dot I = \frac{p_2ET}{g_3 + T} - \mu_3I + s_2$, with positive parameters $c, \mu_2, p_1, g_1, r_2, b, a, g_2, p_2, g_3, \mu_3$ and treatment rates $s_1 > 0$, $s_2 \ge 0$. Let $I^* = s_2/\mu_3$ and assume $\mu_2 > p_1I^*/(g_1 + I^*)$, so that $(E^*, 0, I^*)$ with $E^* = s_1/\left( \mu_2 - p_1I^*/(g_1 + I^*) \right)$ is the tumour-free equilibrium.

**Theorem (Kirschner–Panetta 1998).** Under the hypotheses above the Jacobian at $(E^*, 0, I^*)$ has eigenvalues $r_2 - aE^*/g_2$, $-\mu_2 + p_1I^*/(g_1 + I^*) < 0$ and $-\mu_3 < 0$, hence

$$
\frac{aE^*}{g_2} > r_2 \ \Longrightarrow\ (E^*, 0, I^*) \text{ locally asymptotically stable}, \qquad \frac{aE^*}{g_2} < r_2 \ \Longrightarrow\ (E^*, 0, I^*) \text{ unstable} .
$$

The equality case is nonhyperbolic and needs a separate centre-manifold analysis; it is not covered. The further conclusions of the source, that without treatment the model has tumour-dormant and large-tumour states with limit cycles appearing through Hopf bifurcation as the antigenicity $c$ varies, and that IL-2 alone at tolerated doses does not clear the tumour, are obtained numerically for its estimated parameter values and are not part of the theorem.

## Depends on

None.

## Proof depends on

- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)
- [Lyapunov's indirect method, instability](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Effector–tumour–IL-2 ODE model and its tumour-free equilibrium under treatment
2. Block-triangular structure of the Jacobian at the tumour-free equilibrium and its eigenvalues
3. Linearized stability and instability on either side of the clearance threshold

## Sources

- [D. Kirschner and J. C. Panetta, *Modeling immunotherapy of the tumor - immune interaction*, J. Math. Biol. 37 (1998), 235-252](https://doi.org/10.1007/s002850050127)
