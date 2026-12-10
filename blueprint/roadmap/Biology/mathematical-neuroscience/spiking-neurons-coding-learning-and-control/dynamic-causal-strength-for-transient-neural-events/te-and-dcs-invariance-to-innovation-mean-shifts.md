# TE and DCS invariance to innovation-mean shifts

This page asks whether transfer entropy (TE) and dynamic causal strength (DCS) respond to deterministic perturbations, that is, to changes of the innovation means, in a linear time-inhomogeneous SVAR model. TE and DCS are two time-varying measures of how strongly one signal influences another around transient events.

**Time-inhomogeneous SVAR model.** Two signals (e.g. two brain regions) follow

$$X^1_t=a_t^{\top}X^1_{p,t}+b_t^{\top}X^2_{p,t}+\eta^1_t,\qquad X^2_t=c_t^{\top}X^1_{p,t}+d_t^{\top}X^2_{p,t}+\eta^2_t,$$

with $X^k_{p,t}=(X^k_{t-1},\dots,X^k_{t-p})^{\top}$ the vector of the $p$ past values of signal $k\in\{1,2\}$ ($p$ is the model order), coefficient vectors $a_t,b_t,c_t,d_t\in\mathbb R^p$, and independent Gaussian innovations $\eta^k_t\sim N(k^k_t,\sigma^2_{k,t})$. The innovation means $k^k_t$ and variances $\sigma^2_{k,t}$, like the coefficients, may vary with peri-event time $t$. Peri-event trials are i.i.d. samples of this process. A *deterministic perturbation* is a change of the innovation means $(k^1_t,k^2_t)$.

**Measures.** Here $p(\cdot)$ and $p(\cdot\mid\cdot)$ are the densities and conditional densities of the process at peri-event time $t$. $\mathbb E$ is the expectation over the variables that the integrand depends on. $D_{KL}(p\,\|\,q)=\int p(x)\log\frac{p(x)}{q(x)}\,dx$ is the Kullback-Leibler divergence. Time-varying transfer entropy is

$$\mathrm{TE}_{X^2\to X^1}(t)=\mathbb E\Big[\log\frac{p(X^1_t\mid X^1_{p,t},X^2_{p,t})}{p(X^1_t\mid X^1_{p,t})}\Big].$$

Dynamic causal strength (DCS) compares the mechanism with the post-intervention world in which the arrow $X^2_{p,t}\to X^1_t$ is cut by feeding an independent copy of $X^2_{p,t}$:

$$p_{\mathrm{DCS}}(X^1_t\mid X^1_{p,t})=\int p(X^1_t\mid X^1_{p,t},X^2_{p,t})\,p(X^2_{p,t})\,dX^2_{p,t},\qquad \mathrm{DCS}_{X^2\to X^1}(t)=\mathbb E\,D_{KL}\big(p(X^1_t\mid X^1_{p,t},X^2_{p,t})\,\|\,p_{\mathrm{DCS}}(X^1_t\mid X^1_{p,t})\big).$$

**Proposition.** In the linear SVAR model, TE and DCS are invariant to deterministic perturbations, i.e. to arbitrary changes of the innovation means $(k^1_t,k^2_t)$ at any times.

Consequently, a transient trial-locked drive of the cause region (for instance increasingly strong stimulation) leaves TE and DCS unchanged. As the innovation variance shrinks, they can be made arbitrarily small despite a large effect on the mean of the target.

## Expansion

Shifting the innovation mean $k^2_{t_0}$ by $\alpha$ at time $t_0$ changes the process by the deterministic solution $(U,V)$ of

$$U_t=a_t^{\top}U_{p,t}+b_t^{\top}V_{p,t},\qquad V_t=c_t^{\top}U_{p,t}+d_t^{\top}V_{p,t}+\alpha\,\delta_{t,t_0}.$$

Here $U_{p,t}$ and $V_{p,t}$ are the vectors of past values, formed as for $X^k_{p,t}$. $\delta_{t,t_0}$ is 1 if $t=t_0$ and 0 otherwise. This solution is zero before $t_0$.

So the perturbed joint density of $(X^1_t,X^1_{p,t},X^2_{p,t})$ is the original density translated by $(U_t,U_{p,t},V_{p,t})$, and so are all its conditionals and the cut-arrow mixture. A change of variables removes the translation from every log-ratio, which gives invariance of TE and DCS. General perturbations follow by linearity.

## Sources

- Shao K, Logothetis NK, Besserve M, "Information theoretic measures of causal influences during transient neural events" (2023), Proposition 1 (Section 2.3), <https://doi.org/10.3389/fnetp.2023.1085347>, PMCID PMC10266490.
