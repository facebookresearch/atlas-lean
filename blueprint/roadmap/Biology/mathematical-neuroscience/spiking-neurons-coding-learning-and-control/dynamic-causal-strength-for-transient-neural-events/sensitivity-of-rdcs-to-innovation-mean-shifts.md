# Sensitivity of rDCS to innovation-mean shifts

This page asks whether relative dynamic causal strength (rDCS) responds to deterministic perturbations, that is, to changes of the innovation means, in a linear time-inhomogeneous SVAR model. rDCS compares the causal mechanism with a cut-arrow world that receives the cause as it was at a baseline reference time.

**Time-inhomogeneous SVAR model.** Two signals (e.g. two brain regions) follow

$$X^1_t=a_t^{\top}X^1_{p,t}+b_t^{\top}X^2_{p,t}+\eta^1_t,\qquad X^2_t=c_t^{\top}X^1_{p,t}+d_t^{\top}X^2_{p,t}+\eta^2_t,$$

with $X^k_{p,t}=(X^k_{t-1},\dots,X^k_{t-p})^{\top}$ the vector of the $p$ past values of signal $k\in\{1,2\}$ ($p$ is the model order), coefficient vectors $a_t,b_t,c_t,d_t\in\mathbb R^p$, and independent Gaussian innovations $\eta^k_t\sim N(k^k_t,\sigma^2_{k,t})$. The innovation means $k^k_t$ and variances $\sigma^2_{k,t}$, like the coefficients, may vary with peri-event time $t$. Peri-event trials are i.i.d. samples of this process. A *deterministic perturbation* is a change of the innovation means $(k^1_t,k^2_t)$.

**Relative DCS.** Here $p(\cdot)$ and $p(\cdot\mid\cdot)$ are the densities and conditional densities of the process at peri-event time $t$. $\mathbb E$ is the expectation over $(X^1_{p,t},X^2_{p,t})$. $D_{KL}(p\,\|\,q)=\int p(x)\log\frac{p(x)}{q(x)}\,dx$ is the Kullback-Leibler divergence. Let $t_{\mathrm{ref}}$ be a baseline reference time, typically in a stationary period before the transient perturbations. Let $p_{\mathrm{ref}}$ be the density of $X^2_{p,t_{\mathrm{ref}}}$. rDCS cuts the arrow $X^2_{p,t}\to X^1_t$ and feeds an independent copy of the cause at $t_{\mathrm{ref}}$:

$$p_{\mathrm{rDCS}}(X^1_t\mid X^1_{p,t})=\int p(X^1_t\mid X^1_{p,t},X^2_{p,t}=x)\,p_{\mathrm{ref}}(x)\,dx,\qquad \mathrm{rDCS}_{X^2\to X^1}(t)=\mathbb E\,D_{KL}\big(p(X^1_t\mid X^1_{p,t},X^2_{p,t})\,\|\,p_{\mathrm{rDCS}}(X^1_t\mid X^1_{p,t})\big).$$

**Proposition.** In the linear SVAR model, rDCS is not invariant in general to deterministic perturbations, i.e. to changes of the innovation means $(k^1_t,k^2_t)$.

## Expansion

Shifting the innovation mean $k^2_{t_0}$ by $\alpha$ at a time $t_0$ after $t_{\mathrm{ref}}$ changes the process by the deterministic solution $(U,V)$ of

$$U_t=a_t^{\top}U_{p,t}+b_t^{\top}V_{p,t},\qquad V_t=c_t^{\top}U_{p,t}+d_t^{\top}V_{p,t}+\alpha\,\delta_{t,t_0}.$$

Here $U_{p,t}$ and $V_{p,t}$ are formed as for $X^k_{p,t}$. $\delta_{t,t_0}$ is 1 if $t=t_0$ and 0 otherwise. This solution is zero before $t_0$.

So the joint density of $(X^1_t,X^1_{p,t},X^2_{p,t})$ is translated by $(U_t,U_{p,t},V_{p,t})$. But the rDCS reference mixture uses the cause distribution at $t_{\mathrm{ref}}$, before the perturbation, so the translation does not cancel. Thus a transient trial-locked drive of the cause region (for instance increasingly strong stimulation) is registered by rDCS.

## Sources

- Shao K, Logothetis NK, Besserve M, "Information theoretic measures of causal influences during transient neural events" (2023), Section 2.4 (definition of rDCS, Eq. 11, and the derivation that follows it), <https://doi.org/10.3389/fnetp.2023.1085347>, PMCID PMC10266490.
