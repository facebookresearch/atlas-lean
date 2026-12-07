# Preisach SIR: global infection-free attractor

This page concerns an SIR model with vaccination in which the vaccination rate responds to the infected fraction through a continuous Preisach operator, a weighted family of two-threshold relays. It asks where every trajectory goes when the basic reproduction number $\mathcal{R}_0$ is at most one.

**Non-ideal relay.** For thresholds $\alpha = (\alpha_1, \alpha_2)$ with $\alpha_1 < \alpha_2$ and a continuous input $I(t)$, the relay state $\nu_\alpha(t) \in \{0,1\}$ switches to $1$ when $I$ reaches $\alpha_2$, switches to $0$ when $I$ reaches $\alpha_1$, and otherwise keeps its previous value (with $\nu_\alpha = 1$ whenever $I \ge \alpha_2$ and $\nu_\alpha = 0$ whenever $I \le \alpha_1$).

**Model.** Let $S$, $I$, $R$ be the normalized densities of susceptible, infected and recovered individuals, with $S + I + R = 1$. Let $\beta > 0$ be the transmission rate, $\gamma > 0$ the recovery rate, $\mu > 0$ the birth/mortality rate, and $\delta = \gamma + \mu > \mu$. Consider

$$\dot I = \beta I S - \delta I, \qquad \dot S = -\beta I S - v(t) S - \mu S + \mu,$$

on $D = \{ I > 0, S > 0, S + I \le 1 \}$, where the vaccination rate is the output of a continuous Preisach operator,

$$v(t) = v_{\mathrm{nat}} + \iint_{\Pi} q(\alpha)\,\nu_\alpha(t)\,d\alpha_1\,d\alpha_2, \qquad \Pi = \{ 0 \le \alpha_1 < \alpha_2 \le 1 \},$$

with base vaccination rate $v_{\mathrm{nat}} \ge 0$ and weight density $q > 0$ bounded and measurable on $\Pi$. Each threshold pair $\alpha$ labels a subpopulation (or an intervention policy) that raises vaccination when infection reaches $\alpha_2$ and stops when it falls to $\alpha_1$. The Preisach operator is globally Lipschitz, so the system defines a semiflow on triples $(I, S, \nu)$, where $(I, S) \in D$ and $\nu = (\nu_\alpha)_{\alpha \in \Pi}$ is a measurable family of relay states compatible with $I$ in the sense above. The notation $\nu \equiv 0$ means that every relay is in state $0$. A global attractor is a state to which every trajectory of this semiflow converges.

Let $\mathcal{R}_0 = \beta\mu / (\delta(\mu + v_{\mathrm{nat}}))$.

**Theorem.** The infection-free equilibrium $(0, \mu/(\mu + v_{\mathrm{nat}}), \nu \equiv 0)$ is the global attractor if $\mathcal{R}_0 \le 1$.

## Sources

- J. Kopfová, P. Nábělková, D. Rachinskii, S. C. Rouf, "Dynamics of SIR model with vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator", Journal of Mathematical Biology (2021), Proposition 1, <https://doi.org/10.1007/s00285-021-01629-8>, PMCID PMC8255057.
