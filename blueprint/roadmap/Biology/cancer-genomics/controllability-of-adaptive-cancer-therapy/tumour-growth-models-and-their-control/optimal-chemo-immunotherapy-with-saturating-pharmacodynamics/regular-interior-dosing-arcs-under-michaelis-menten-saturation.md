# Regular interior dosing arcs under Michaelis–Menten saturation

In the chemo-immunotherapy model of [Three-regime optimal dosing under Michaelis–Menten saturation in chemo-immunotherapy](three-regime-optimal-dosing-under-michaelis-menten-saturation.md), with exposure weights $A, B > 0$ and dose bounds $u_{\max}, v_{\max} \ge 0$, let the switching potential $\Phi_u$ be continuous on an open time interval, and let a chemotherapy dose $u^*$ lie strictly inside its bounds there and minimize the Hamiltonian pointwise: at every time $t$ of the interval, $0 < u^*(t) < u_{\max}$ and $u^*(t)$ minimizes $w \mapsto A w + \Phi_u(t)\, w/(1+w)$ over $[0, u_{\max}]$. Then at every such $t$ the switching potential is negative, $\Phi_u(t) < 0$, this function of $w$ is stationary at $u^*(t)$ with strictly positive second derivative there (the strict Legendre condition), so that the interval is a regular interior arc, not a singular one, and $u^*(t) = -1 + \sqrt{-\Phi_u(t)/A}$; and $u^*$ is continuous on the interval, a continuously modulated dosing arc. The same holds for the immunotherapy dose $v^*$, with $(B, \Phi_v, v_{\max})$ in place of $(A, \Phi_u, u_{\max})$, on its own open interval.

## Expansion

Statement prerequisites:

- [Three-regime optimal dosing under Michaelis–Menten saturation in chemo-immunotherapy](three-regime-optimal-dosing-under-michaelis-menten-saturation.md)

## Sources

- Bereket Sitotaw Kidane, Md Samiul Haque Motayed, Shuo Wang, "Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B 38 (2026), 280–302, <https://doi.org/10.3934/dcdsb.2026072>. Published version of arXiv:2609.11213, cited next; locators there refer to the arXiv version.
- Bereket Sitotaw Kidane, Md Samiul Haque Motayed, Shuo Wang, "Optimal chemo-immunotherapy scheduling: A hybrid QPSO-SQP approach with Michaelis-Menten pharmacodynamics", arXiv (2026). Section 3 ("Implications for optimal-control structure" and "Structural contrast: control-affine vs. saturating pharmacodynamics"). <https://doi.org/10.48550/arXiv.2609.11213>
