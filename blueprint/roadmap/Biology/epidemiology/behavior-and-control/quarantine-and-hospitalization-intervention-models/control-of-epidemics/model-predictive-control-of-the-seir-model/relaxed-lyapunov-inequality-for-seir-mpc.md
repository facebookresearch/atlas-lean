# Relaxed Lyapunov inequality for SEIR MPC

This page concerns model predictive control (MPC) of the SEIR epidemic model under input limits and an infection cap, using a quadratic running cost and no terminal cost or terminal constraint. It asks whether a long enough prediction horizon makes the optimal value function decrease along the closed loop from admissible states whose infections are not too small.

**Setting.** Population fractions $S, E, I, R$ follow the controlled SEIR model

$$\dot S = -\beta(t)SI, \qquad \dot E = \beta(t)SI - \eta E, \qquad \dot I = \eta E - \gamma(t)I, \qquad \dot R = \gamma(t)I,$$

with $S + E + I + R = 1$, incubation rate $\eta > 0$, and inputs $\beta(t) \in [\beta_{\min},\beta_{\mathrm{nom}}]$ (social distancing lowers the contact rate) and $\gamma(t) \in [\gamma_{\mathrm{nom}},\gamma_{\max}]$ (quarantine raises the removal rate), $0 < \beta_{\min} < \beta_{\mathrm{nom}}$, $0 < \gamma_{\mathrm{nom}} < \gamma_{\max}$. An admissible input is a measurable, locally essentially bounded function $u = (\beta,\gamma)$ with values in these intervals for all $t \ge 0$, and $x(t;x^0,u)$ denotes the state at time $t$ from $x^0$ under $u$. The state $x = (S,E,I)$ must satisfy the hospital-capacity constraint $I(t) \le I_{\max}$, defining the state set $\mathbb{X}$. Define

- the **admissible set** (viability kernel) $\mathcal{A} = \{x^0 \in \mathbb{X} : \exists$ admissible input with $x(t) \in \mathbb{X}$ for all $t \ge 0\}$;
- the box $\mathbb{X}_{\mathrm{M}} = \{x \in \mathbb{X} : S \le \gamma_{\mathrm{nom}}/\beta_{\mathrm{nom}},\ E \le \gamma_{\mathrm{nom}}I_{\max}/\eta\}$;
- the continuum of disease-free equilibria $\mathcal{E} = \{E = I = 0\}$ and $\mathcal{E}_{\mathrm{nom}} = \mathcal{E} \cap \{S \le \gamma_{\mathrm{nom}}/\beta_{\mathrm{nom}}\}$;
- $\mathcal{A}' = \mathcal{A} \setminus \{x^0 : S^0 \ge \gamma_{\mathrm{nom}}/\beta_{\mathrm{nom}},\ I^0 \le \varepsilon\}$ for a small $\varepsilon \in (0,1]$.

For a running cost $\ell$, the optimal value function $V_T(x^0)$ is the infimum of $\int_0^T \ell\big(x(s;x^0,u),u(s)\big)\,ds$ over admissible inputs $u$ with $x(t;x^0,u) \in \mathbb{X}$ for all $t \in [0,T]$, and $u^\star$ denotes a minimizer. The MPC feedback solves this problem from the current state $x^0$, applies $u^\star$ on $[0,\delta]$, sets the new state to $x(\delta;x^0,u^\star)$ and repeats. $\|\cdot\|$ is the Euclidean norm, and $x^\top Qx = E^2 + I^2$ below.

**Theorem.** Consider MPC with sampling period $\delta > 0$, prediction horizon $T = N\delta$ and the quadratic running cost (the source's (6)) $\ell(x,u) = \lambda x^\top Qx + (1-\lambda)\|u - u_{\mathrm{nom}}\|^2$ with $Q = \mathrm{diag}(0,1,1)$, $u_{\mathrm{nom}} = (\beta_{\mathrm{nom}},\gamma_{\mathrm{nom}})$ and a fixed $\lambda \in (0,1]$ (penalizing the exposed and infectious fractions and deviation of the inputs from their nominal values), with no terminal cost and no terminal constraint. For every $\delta > 0$ there exist a finite horizon $T$ and $\alpha \in (0,1)$ such that the optimal value function $V_T$ satisfies the relaxed Lyapunov inequality

$$V_T\big(x(\delta;x^0,u^\star)\big) \le V_T(x^0) - (1-\alpha)\int_0^\delta \ell\big(x(s;x^0,u^\star),u^\star(s)\big)\,ds \qquad \text{for all } x^0 \in \mathcal{A}'.$$

Consequently, for $T$ large enough the finite-horizon optimal control problems are recursively feasible from every $x^0 \in \mathcal{A}'$, the closed loop respects the infection cap, and it converges to an equilibrium in $\mathcal{E}_{\mathrm{nom}}$: the admissible set (minus an arbitrarily thin layer) is a domain of attraction of the disease-free equilibria under the MPC feedback.

## Expansion

The key ingredient replacing terminal conditions is cost controllability: on $\mathbb{X}_{\mathrm{M}}$, applying the nominal input makes $E$ and $I$ decay exponentially, so the infinite-horizon value $V_\infty$ (the infimum of the same integral over $[0,\infty)$, over admissible inputs keeping the state in $\mathbb{X}$ for all $t \ge 0$) satisfies $V_\infty(x^0) \le \rho\,\ell^\star(x^0)$ for a constant $\rho$, where $\ell^\star(x) = \min_u \ell(x,u) = \lambda(E^2 + I^2)$ is the minimal stage cost, the minimum taken over input values in the intervals above. Outside the box, any admissible state with not-too-small infection reaches $\mathbb{X}_{\mathrm{M}}$ in uniformly bounded time under maximal intervention, which bounds $V_\infty$ uniformly on $\mathcal{A}'$; the excluded layer contains states with very few infectious individuals and many susceptibles, from which the time to reach the box is unbounded. Standard MPC theory (Grüne–Pannek style) turns these bounds into the relaxed Lyapunov inequality with $\alpha \to 0$ as $T \to \infty$, giving recursive feasibility and asymptotic convergence.

## Sources

- Willem Esterhuizen, Philipp Sauerteig, Stefan Streif and Karl Worthmann, "MPC without Terminal Ingredients Tailored to the SEIR Compartmental Epidemic Model", Systems & Control Letters 193 (2024) 105908, <https://doi.org/10.1016/j.sysconle.2024.105908>. Read in its arXiv version, arXiv:2403.09151v2 (10 June 2024), <https://arxiv.org/abs/2403.09151v2>, which states this result in Section 3, Theorem 1 and the paragraph introducing it; <https://doi.org/10.48550/arXiv.2403.09151>. The published version did not open.
