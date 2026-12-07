# Bang–bang extremals of control-affine chemo-immunotherapy models

In the control-affine (log-kill) setting, where the therapy effect is linear in the dose, the state $w$ obeys $\dot w = f(w) + g_u(w)\,u + g_v(w)\,v$ with controls $u(t) \in [0, u_{\max}]$ and $v(t) \in [0, v_{\max}]$, and the running cost is $L(w, u, v) = \ell(w) + A u + B v$ with linear exposure penalties. With costate $\lambda$, the Hamiltonian is $H = L + \lambda^{\top}\big(f(w) + g_u(w)\,u + g_v(w)\,v\big)$.

**Proposition.** In the control-affine (log-kill) model with the same cost, the Hamiltonian is affine in the controls, $H(w, \lambda, u, v) = H(w, \lambda, 0, 0) + \varphi_u u + \varphi_v v$, with switching functions $\varphi_u = A + \lambda^{\top} g_u(w)$ and $\varphi_v = B + \lambda^{\top} g_v(w)$. Along an extremal, for almost every $t$, the minimum principle gives $u(t) = 0$ where $\varphi_u > 0$ and $u(t) = u_{\max}$ where $\varphi_u < 0$, and likewise for $v$ with $\varphi_v$; so each control is at a bound wherever its switching function is nonzero, and where a switching function vanishes, $H$ does not depend on that control.

## Remarks

The source: "In the classical control-affine setting with linear exposure cost, $\dot w=f(w)+g_u(w)u+g_v(w)v$, $L(w,u,v)=\ell(w)+Au+Bv$, the Hamiltonian is affine in each control channel. Consequently, unless a singular-arc condition holds, PMP selects boundary controls (bang–bang-type behavior) by a sign rule on the switching functions" (Section 3); it calls the classical formulations, "in which cytotoxic effect is linear in drug exposure", the log-kill hypothesis (Section 2).

## Sources

- Bereket Sitotaw Kidane, Md Samiul Haque Motayed, Shuo Wang, "Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B 38 (2026), 280–302, <https://doi.org/10.3934/dcdsb.2026072>. Published version of arXiv:2609.11213, cited next; locators there refer to the arXiv version.
- Bereket Sitotaw Kidane, Md Samiul Haque Motayed, Shuo Wang, "Optimal chemo-immunotherapy scheduling: A hybrid QPSO-SQP approach with Michaelis-Menten pharmacodynamics", arXiv (2026). Section 2 and Section 3 ("Structural contrast: control-affine vs. saturating pharmacodynamics"). <https://doi.org/10.48550/arXiv.2609.11213>
