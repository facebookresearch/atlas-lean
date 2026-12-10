# Preisach SIR: no cycles for convex narrow loops

This page concerns an SIR model with vaccination whose vaccination rate is the output of a continuous Preisach operator driven by the infected fraction. It asks when, for basic reproduction number $\mathcal{R}_0$ above one, periodic outbreaks are excluded in terms of the shape and the width of the hysteresis loops.

**Non-ideal relay.** For thresholds $\alpha = (\alpha_1, \alpha_2)$ with $\alpha_1 < \alpha_2$ and a continuous input $I(t)$, the relay state $\nu_\alpha(t) \in \{0,1\}$ switches to $1$ when $I$ reaches $\alpha_2$, switches to $0$ when $I$ reaches $\alpha_1$, and otherwise keeps its previous value (with $\nu_\alpha = 1$ whenever $I \ge \alpha_2$ and $\nu_\alpha = 0$ whenever $I \le \alpha_1$).

**Model.** Let $S$, $I$, $R$ be the normalized densities of susceptible, infected and recovered individuals, with $S + I + R = 1$. Let $\beta > 0$ be the transmission rate, $\gamma > 0$ the recovery rate, $\mu > 0$ the birth/mortality rate, and $\delta = \gamma + \mu > \mu$. Consider

$$\dot I = \beta I S - \delta I, \qquad \dot S = -\beta I S - v(t) S - \mu S + \mu,$$

on $D = \{ I > 0, S > 0, S + I \le 1 \}$, where the vaccination rate is the output of a continuous Preisach operator,

$$v(t) = v_{\mathrm{nat}} + \iint_{\Pi} q(\alpha)\,\nu_\alpha(t)\,d\alpha_1\,d\alpha_2, \qquad \Pi = \{ 0 \le \alpha_1 < \alpha_2 \le 1 \},$$

with base vaccination rate $v_{\mathrm{nat}} \ge 0$ and weight density $q > 0$ bounded and measurable on $\Pi$. The Preisach operator is globally Lipschitz, so the system defines a semiflow on triples $(I, S, \nu)$, where $(I, S) \in D$ and $\nu = (\nu_\alpha)_{\alpha \in \Pi}$ is a measurable family of relay states compatible with $I$ in the sense above; a trajectory is an orbit of this semiflow. An endemic equilibrium is an equilibrium triple $(I^*, S^*, \nu)$ of the semiflow with $I^* > 0$.

Let $\mathcal{R}_0 = \beta\mu / (\delta(\mu + v_{\mathrm{nat}}))$.

**Loops and loop width.** A periodic input $I(t)$ is simple when every local minimum is its global minimum and every local maximum is its global maximum. Fix levels $I_1 < I_2$ in $[0,1]$ and a simple periodic input with minimum $I_1$ and maximum $I_2$. After one period the Preisach output is $v = \bar v(I)$ while $I$ increases and $v = \hat v(I)$ while $I$ decreases, for $I_1 \le I \le I_2$; $\bar v$ is the ascending branch and $\hat v$ the descending branch, and their graphs form the input–output loop. The loop is convex when $\bar v$ is convex and $\hat v$ is concave. The width $\hat v(I) - \bar v(I)$ depends only on $I_1$, $I_2$ and $I$, not on the initial relay states. The relative loop width is

$$L = \max_{0 \le I_1 < I_2 \le 1} \frac{1}{I_2 - I_1} \max_{I_1 \le I \le I_2} \big(\hat v(I) - \bar v(I)\big),$$

where the outer maximum runs over all pairs of levels $I_1 < I_2$ in $[0,1]$, the inner maximum over all input values $I$ between $I_1$ and $I_2$, and $\bar v$, $\hat v$ are the branches of the loop for that pair.

**Theorem.** Let $\mathcal{R}_0 > 1$. Suppose every input–output loop of the Preisach operator for a simple periodic input is convex (ascending branch convex, descending branch concave), which holds for a uniform or nearly uniform density $q$, and that the relative loop width $L$ is sufficiently small. Then there are no periodic solutions and every trajectory converges to an endemic equilibrium.

## Expansion

Between switching moments the vaccination rate follows a single monotone branch of the Preisach operator, so the trajectory solves a planar ODE with a Korobeinikov-type Lyapunov function for that branch. Convexity of the loops makes the sublevel sets of the branch Lyapunov functions convex, and a small loop width bounds the jump between the Lyapunov functions of the two branches incurred at each switch, which rules out the periodic orbit. With a single relay (perfectly homogeneous response) a stable endemic equilibrium can instead coexist with a stable periodic orbit, so heterogeneity of the behavioral response is what stabilizes the endemic state.

## Sources

- J. Kopfová, P. Nábělková, D. Rachinskii, S. C. Rouf, "Dynamics of SIR model with vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator", Journal of Mathematical Biology (2021), Theorem 2, <https://doi.org/10.1007/s00285-021-01629-8>, PMCID PMC8255057.
