# Invariance of transfer entropy and causal strength to deterministic perturbations

**Time-inhomogeneous SVAR model.** Fix an order $p\ge 0$ and an integer observation interval $[s,t]$. At each time $u$ in the interval two real signals (e.g. two brain regions) follow

$$X^1_u=a_u^{\top}X^1_{p,u}+b_u^{\top}X^2_{p,u}+\eta^1_u,\qquad X^2_u=c_u^{\top}X^1_{p,u}+d_u^{\top}X^2_{p,u}+\eta^2_u,$$

with $X^j_{p,u}=(X^j_{u-1},\dots,X^j_{u-p})^{\top}$ (empty for $p=0$). The innovations $\eta^j_u\sim N(k^j_u,\sigma^2_{j,u})$ are independent of each other and, as a pair, independent of the past. Their means and strictly positive variances, like the coefficient vectors, may vary with peri-event time. Peri-event trials are i.i.d. samples of this process. For initialization take a fixed jointly Gaussian law, possibly singular, for $(X^1_{p,s},X^2_{p,s})$.

**Measures.** Use natural logarithms and extended nonnegative information values. Time-varying transfer entropy is the conditional mutual information of the target and the source history given the target history:

$$\mathrm{TE}_{X^2\to X^1}(t)=\mathbb E\Big[\log\frac{p(X^1_t\mid X^1_{p,t},X^2_{p,t})}{p(X^1_t\mid X^1_{p,t})}\Big].$$

Dynamic causal strength (DCS) compares the mechanism with the post-intervention world in which the arrow $X^2_{p,t}\to X^1_t$ is cut by feeding an independent copy of $X^2_{p,t}$. For every pair of histories $x,y$, even off the observational support, use the structural law $P_t(\cdot\mid x,y)=N(a_t^\top x+b_t^\top y+k^1_t,\sigma^2_{1,t})$. Write $\rho_r$ for the law of $X^2_{p,r}$. Then

$$P_{\mathrm{DCS}}(\cdot\mid x)=\int P_t(\cdot\mid x,y)\,\rho_t(dy),\qquad \mathrm{DCS}_{X^2\to X^1}(t)=\mathbb E\,D_{KL}\big(P_t(\cdot\mid X^1_{p,t},X^2_{p,t})\,\|\,P_{\mathrm{DCS}}(\cdot\mid X^1_{p,t})\big).$$

Relative DCS (rDCS) instead feeds an independent copy of the cause history at a baseline reference time $s\le t_{\mathrm{ref}}<t$, replacing $\rho_t$ by $\rho_{t_{\mathrm{ref}}}$ in the mixture.

**Proposition 1.** Shao, Logothetis and Besserve state that in the linear SVAR model, TE and DCS are invariant to deterministic perturbations, i.e. to arbitrary changes of the innovation means $(k^1_u,k^2_u)$ at any times, with the coefficients, variances and initial law fixed. In contrast, they state that there exist a model, a baseline and a change of innovation means after that baseline for which rDCS changes. (Proposition 1) (not read; unverified)

## Remarks

The source's claims beyond the statement above.

- A transient trial-locked drive of the cause region (for instance increasingly strong stimulation) leaves TE and DCS unchanged and, as the innovation variance shrinks, they can be made arbitrarily small despite a large effect on the mean of the target, whereas rDCS registers the induced change; in a stationary system DCS and rDCS coincide. (Shao, Logothetis and Besserve, Sections 2.2–2.4 and Proposition 1) (not read; unverified)
- TE has a further defect for strongly synchronised signals: as the effect becomes predictable from its own past, TE vanishes even though the coupling is unchanged, while DCS stays positive. (Shao, Logothetis and Besserve, Sections 2.2–2.4) (not read; unverified)
- For spontaneous events, trials must be aligned on the putative cause: selecting and aligning on threshold crossings of the effect biases the measures and can even reverse the inferred direction. (Shao, Logothetis and Besserve, Section 2.5) (not read; unverified)

## Sources

- Shao K, Logothetis NK, Besserve M, "Information theoretic measures of causal influences during transient neural events" (2023), SVAR model (2a)-(2b), the definitions of TE, DCS and rDCS (Sections 2.2-2.4), Proposition 1, and Section 2.5 on alignment, <https://doi.org/10.3389/fnetp.2023.1085347>, PMCID PMC10266490 (not read; unverified).
