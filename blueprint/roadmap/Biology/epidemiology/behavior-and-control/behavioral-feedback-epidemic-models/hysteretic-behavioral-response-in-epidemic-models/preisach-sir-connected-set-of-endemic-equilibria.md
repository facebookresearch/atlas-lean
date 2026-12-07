# Preisach SIR: connected set of endemic equilibria

This page concerns the equilibrium states of an SIR model with vaccination whose vaccination rate is the output of a continuous Preisach operator driven by the infected fraction. It describes the set of endemic equilibria when the basic reproduction number $\mathcal{R}_0$ exceeds one.

**Non-ideal relay.** For thresholds $\alpha = (\alpha_1, \alpha_2)$ with $\alpha_1 < \alpha_2$ and a continuous input $I(t)$, the relay state $\nu_\alpha(t) \in \{0,1\}$ switches to $1$ when $I$ reaches $\alpha_2$, switches to $0$ when $I$ reaches $\alpha_1$, and otherwise keeps its previous value (with $\nu_\alpha = 1$ whenever $I \ge \alpha_2$ and $\nu_\alpha = 0$ whenever $I \le \alpha_1$). A family of relay states $\nu = (\nu_\alpha)_{\alpha \in \Pi}$ is compatible with an input value $I^*$ when it is measurable, $\nu_\alpha = 1$ whenever $I^* \ge \alpha_2$ and $\nu_\alpha = 0$ whenever $I^* \le \alpha_1$; for $\alpha_1 < I^* < \alpha_2$ either value is allowed.

**Model.** Let $S$, $I$, $R$ be the normalized densities of susceptible, infected and recovered individuals, with $S + I + R = 1$. Let $\beta > 0$ be the transmission rate, $\gamma > 0$ the recovery rate, $\mu > 0$ the birth/mortality rate, and $\delta = \gamma + \mu > \mu$. Consider

$$\dot I = \beta I S - \delta I, \qquad \dot S = -\beta I S - v(t) S - \mu S + \mu,$$

on $D = \{ I > 0, S > 0, S + I \le 1 \}$, where the vaccination rate is the output of a continuous Preisach operator,

$$v(t) = v_{\mathrm{nat}} + \iint_{\Pi} q(\alpha)\,\nu_\alpha(t)\,d\alpha_1\,d\alpha_2, \qquad \Pi = \{ 0 \le \alpha_1 < \alpha_2 \le 1 \},$$

with base vaccination rate $v_{\mathrm{nat}} \ge 0$ and weight density $q > 0$ bounded and measurable on $\Pi$. The Preisach operator is globally Lipschitz, so the system defines a semiflow on triples $(I, S, \nu)$ with $(I, S) \in D$ and $\nu$ compatible with $I$. An endemic equilibrium is an equilibrium triple $(I^*, S^*, \nu)$ of this semiflow with $I^* > 0$; $\nu_\alpha$ below denotes its relay states and $d\alpha = d\alpha_1\,d\alpha_2$.

Let $\mathcal{R}_0 = \beta\mu / (\delta(\mu + v_{\mathrm{nat}}))$.

**Proposition.** If $\mathcal{R}_0 > 1$, the endemic equilibria form a connected continuum

$$I^* = \frac{\mu}{\delta} - \frac{\mu + v_0}{\beta}, \qquad S^* = \frac{\delta}{\beta}, \qquad v_0 = v_{\mathrm{nat}} + \iint_\Pi \nu_\alpha q(\alpha)\,d\alpha,$$

indexed by the relay states compatible with $I^*$; all share the same susceptible fraction $S^*$ but have different vaccination rates and infected fractions.

## Sources

- J. Kopfová, P. Nábělková, D. Rachinskii, S. C. Rouf, "Dynamics of SIR model with vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator", Journal of Mathematical Biology (2021), Section 3 (endemic equilibria (27)–(28)), <https://doi.org/10.1007/s00285-021-01629-8>, PMCID PMC8255057.
