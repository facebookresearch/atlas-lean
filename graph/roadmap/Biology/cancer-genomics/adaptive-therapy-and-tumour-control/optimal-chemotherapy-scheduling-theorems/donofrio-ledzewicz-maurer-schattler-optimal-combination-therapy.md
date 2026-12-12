# d'Onofrio-Ledzewicz-Maurer-Schattler theorem on optimal delivery of combined anti-angiogenic and cytotoxic therapy

For combined anti-angiogenic and cytotoxic therapy of the Hahnfeldt model with dose budgets and free terminal time, the minimum principle makes each optimal dose take its maximal or zero value wherever its switching function is nonzero; computed protocols give one late cytotoxic interval.

Let tumour volume $p$ and carrying capacity $q$ satisfy $\dot p = -\xi p\ln(p/q) - \varphi pv$, $\dot q = bp - (\mu + dp^{2/3})q - Guq - \eta qv$, with measurable anti-angiogenic dose $u(t) \in [0, u_{\max}]$, cytotoxic dose $v(t) \in [0, v_{\max}]$, budgets $\int_0^T u\,dt \le A$ and $\int_0^T v\,dt \le B$, free terminal time $T$, positive parameters and $p(0), q(0) > 0$; the objective is to minimize $p(T)$. Rescaling time by $t = Ts$, $s \in [0, 1]$, with $T$ as an additional constant state, turns this into a fixed-time problem. Let $H$ be the Hamiltonian with multipliers $(\lambda_p, \lambda_q)$ for the states and $(\nu_u, \nu_v) \ge 0$ for the budgets, and let $\Phi_u = -G\lambda_qq + \nu_u$ and $\Phi_v = -\varphi\lambda_pp - \eta\lambda_qq + \nu_v$ be the switching functions.

**Theorem (d'Onofrio–Ledzewicz–Maurer–Schättler 2009).** Under the hypotheses above every optimal control pair $(u^*, v^*)$ satisfies the minimum principle, the Hamiltonian vanishes identically along it (free terminal time), and for almost every $t$

$$
v^*(t) = \begin{cases} v_{\max} & \text{if } \Phi_v(t) < 0, \\ 0 & \text{if } \Phi_v(t) > 0, \end{cases} \qquad u^*(t) = \begin{cases} u_{\max} & \text{if } \Phi_u(t) < 0, \\ 0 & \text{if } \Phi_u(t) > 0 . \end{cases}
$$

On intervals where a switching function vanishes identically the corresponding control may be singular; its value is then determined by higher derivatives of the switching function, which involve both controls, and is not characterized here. For the initial conditions and budgets studied in the source, the numerically computed protocols give the anti-angiogenic agent in a bang–singular–bang pattern and the cytotoxic agent at full dose on a single interval during the singular phase, with strong local optimality checked numerically; these are numerical results for those data.

## Depends on

None.

## Proof depends on

- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Combined-therapy tumour–vasculature control system with dose budgets and free terminal time
2. Time rescaling to a fixed-time problem, the minimum principle and the vanishing Hamiltonian
3. Bang-bang structure off the zero sets of the switching functions and the source's numerical protocols

## Sources

- [A. d'Onofrio, U. Ledzewicz, H. Maurer and H. Schattler, *On optimal delivery of combination therapy for tumors*, Math. Biosci. 222 (2009), 13-26](https://doi.org/10.1016/j.mbs.2009.08.004)
