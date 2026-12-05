# Bang–bang extremals of control-affine chemo-immunotherapy models

In the control-affine (log-kill) setting, where the therapy effect is linear in the dose, the state $w$ obeys $\dot w = f(w) + g_u(w)\,u + g_v(w)\,v$ with controls $u(t) \in [0, u_{\max}]$ and $v(t) \in [0, v_{\max}]$, and the running cost is $L(w, u, v) = \ell(w) + A u + B v$ with linear exposure penalties. With costate $\lambda$, the Hamiltonian is $H = L + \lambda^{\top}\big(f(w) + g_u(w)\,u + g_v(w)\,v\big)$.

**Proposition.** In the control-affine (log-kill) model with the same cost, the Hamiltonian is affine in each control, and extremals are bang–bang except on singular arcs, the minimum principle selecting boundary controls by a sign rule on the switching functions.

## Remarks

The source: "In the classical control-affine setting with linear exposure cost, $\dot w=f(w)+g_u(w)u+g_v(w)v$, $L(w,u,v)=\ell(w)+Au+Bv$, the Hamiltonian is affine in each control channel. Consequently, unless a singular-arc condition holds, PMP selects boundary controls (bang–bang-type behavior) by a sign rule on the switching functions" (Section 3); it calls the classical formulations, "in which cytotoxic effect is linear in drug exposure", the log-kill hypothesis (Section 2).

## Expansion

Derived here, not stated in the source: $H$ is affine in $u$ with coefficient $A + \lambda^{\top} g_u(w)$, its switching function, so on $[0, u_{\max}]$ it is minimized at $u = 0$ where that function is positive and at $u = u_{\max}$ where it is negative; likewise for $v$ with $B + \lambda^{\top} g_v(w)$. Where a switching function vanishes on an interval, the minimum condition leaves that control undetermined, which is a singular arc.

## Sources

- Bereket Sitotaw Kidane, Md Samiul Haque Motayed, Shuo Wang, "Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B 38 (2026), 280–302, <https://doi.org/10.3934/dcdsb.2026072>. Published version of arXiv:2609.11213, cited next; locators there refer to the arXiv version.
- Bereket Sitotaw Kidane, Md Samiul Haque Motayed, Shuo Wang, "Optimal chemo-immunotherapy scheduling: A hybrid QPSO-SQP approach with Michaelis-Menten pharmacodynamics", arXiv (2026). Section 2 and Section 3 ("Structural contrast: control-affine vs. saturating pharmacodynamics"). <https://doi.org/10.48550/arXiv.2609.11213>
