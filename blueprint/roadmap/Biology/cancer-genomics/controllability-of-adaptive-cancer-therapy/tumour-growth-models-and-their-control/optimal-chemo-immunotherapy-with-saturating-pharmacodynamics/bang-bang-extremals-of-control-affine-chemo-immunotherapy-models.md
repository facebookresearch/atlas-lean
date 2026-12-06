# Bang–bang extremals of control-affine chemo-immunotherapy models

In the control-affine (log-kill) setting, where the therapy effect is linear in the dose, the state $w$ obeys $\dot w = f(w) + g_u(w)\,u + g_v(w)\,v$ with controls $u(t) \in [0, u_{\max}]$ and $v(t) \in [0, v_{\max}]$, and the running cost is $L(w, u, v) = \ell(w) + A u + B v$ with linear exposure penalties. With costate $\lambda$, the Hamiltonian is $H = L + \lambda^{\top}\big(f(w) + g_u(w)\,u + g_v(w)\,v\big)$.

**Proposition.** In the control-affine (log-kill) model with linear exposure cost, the Hamiltonian is affine in each control channel; consequently, unless a singular-arc condition holds, the minimum principle selects boundary controls (bang–bang-type behaviour) by a sign rule on the switching functions.

## Remarks

**The source's version.** Kidane, Motayed and Wang write: "In the classical control-affine setting with linear exposure cost, $\dot w=f(w)+g_u(w)u+g_v(w)v$, $L(w,u,v)=\ell(w)+Au+Bv$, the Hamiltonian is affine in each control channel. Consequently, unless a singular-arc condition holds, PMP selects boundary controls (bang–bang-type behavior) by a sign rule on the switching functions" (Section 3); they write: "Classical optimal-control formulations for chemotherapy typically rely on the log-kill hypothesis, in which cytotoxic effect is linear in drug exposure, yielding a control-affine system" (Section 2). Their abstract says that a control-affine formulation "generically yields boundary-selected (bang–bang-type) protocols unless singular arcs occur". The source does not define a singular-arc condition; in its minimum-time case it speaks of "a sustained singular interval ($\Phi_{u}(t)\equiv 0$ on a nontrivial time set)" (Section 5.3).

## Sources

- Bereket Sitotaw Kidane, Md Samiul Haque Motayed, Shuo Wang, "Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B 38 (2026), 280–302, <https://doi.org/10.3934/dcdsb.2026072>. Published version of arXiv:2609.11213, cited next; locators there refer to the arXiv version.
- Bereket Sitotaw Kidane, Md Samiul Haque Motayed, Shuo Wang, "Optimal chemo-immunotherapy scheduling: A hybrid QPSO-SQP approach with Michaelis-Menten pharmacodynamics", arXiv (2026). Abstract, Section 2, Section 3 ("Structural contrast: control-affine vs. saturating pharmacodynamics") and Section 5.3. <https://doi.org/10.48550/arXiv.2609.11213>
