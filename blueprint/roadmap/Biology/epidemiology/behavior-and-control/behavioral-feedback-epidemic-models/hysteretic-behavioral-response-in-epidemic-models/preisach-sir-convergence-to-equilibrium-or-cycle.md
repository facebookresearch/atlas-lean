# Preisach SIR: convergence to equilibrium or cycle

This page concerns the long-time behavior of an SIR model with vaccination whose vaccination rate is the output of a continuous Preisach operator driven by the infected fraction. It asks which limits a trajectory can have when the basic reproduction number $\mathcal{R}_0$ exceeds one.

**Non-ideal relay.** For thresholds $\alpha = (\alpha_1, \alpha_2)$ with $\alpha_1 < \alpha_2$ and a continuous input $I(t)$, the relay state $\nu_\alpha(t) \in \{0,1\}$ switches to $1$ when $I$ reaches $\alpha_2$, switches to $0$ when $I$ reaches $\alpha_1$, and otherwise keeps its previous value (with $\nu_\alpha = 1$ whenever $I \ge \alpha_2$ and $\nu_\alpha = 0$ whenever $I \le \alpha_1$).

**Model.** Let $S$, $I$, $R$ be the normalized densities of susceptible, infected and recovered individuals, with $S + I + R = 1$. Let $\beta > 0$ be the transmission rate, $\gamma > 0$ the recovery rate, $\mu > 0$ the birth/mortality rate, and $\delta = \gamma + \mu > \mu$. Consider

$$\dot I = \beta I S - \delta I, \qquad \dot S = -\beta I S - v(t) S - \mu S + \mu,$$

on $D = \{ I > 0, S > 0, S + I \le 1 \}$, where the vaccination rate is the output of a continuous Preisach operator,

$$v(t) = v_{\mathrm{nat}} + \iint_{\Pi} q(\alpha)\,\nu_\alpha(t)\,d\alpha_1\,d\alpha_2, \qquad \Pi = \{ 0 \le \alpha_1 < \alpha_2 \le 1 \},$$

with base vaccination rate $v_{\mathrm{nat}} \ge 0$ and weight density $q > 0$ bounded and measurable on $\Pi$. The Preisach operator is globally Lipschitz, so the system defines a semiflow on triples $(I, S, \nu)$, where $(I, S) \in D$ and $\nu = (\nu_\alpha)_{\alpha \in \Pi}$ is a measurable family of relay states compatible with $I$ in the sense above; a trajectory is an orbit of this semiflow.

An endemic equilibrium is an equilibrium triple $(I^*, S^*, \nu)$ of the semiflow with $I^* > 0$. A simple periodic orbit is a periodic solution $(I(t), S(t), \nu(t))$ whose component $I$ is a simple periodic input: every local minimum of $I$ is its global minimum and every local maximum is its global maximum, so over one period $I$ increases from its global minimum to its global maximum and then decreases back.

Let $\mathcal{R}_0 = \beta\mu / (\delta(\mu + v_{\mathrm{nat}}))$.

**Theorem.** (Poincaré–Bendixson-type alternative.) If $\mathcal{R}_0 > 1$, every trajectory converges either to an endemic equilibrium or to a simple periodic orbit.

## Expansion

Between switching moments the vaccination rate follows a single monotone branch $\tilde v(I)$ of the Preisach operator, so the trajectory solves a planar ODE with a Korobeinikov-type Lyapunov function

$$V(I,S) = S - S^*\ln\frac{S}{S^*} + I - I^*\ln\frac{I}{I^*} + \frac{1}{\beta}\int_{I^*}^{I} \frac{\tilde v(i) - \tilde v(I^*)}{i}\,di, \qquad \dot V = -\frac{\mu (S - S^*)^2}{S^* S} \le 0,$$

where $S^* = \delta/\beta$ and $I^*$ is the infected fraction of the equilibrium of that planar ODE, $I^* = \mu/\delta - (\mu + \tilde v(I^*))/\beta$. Trajectories crossing the nullcline $S = S^*$ only finitely often eventually stay on one branch and converge. For infinitely many crossings, the successive crossing points are compared arc by arc, which forces convergence to a simple periodic orbit along which the operator traces a hysteresis loop.

## Sources

- J. Kopfová, P. Nábělková, D. Rachinskii, S. C. Rouf, "Dynamics of SIR model with vaccination and heterogeneous behavioral response of individuals modeled by the Preisach operator", Journal of Mathematical Biology (2021), Theorem 1, <https://doi.org/10.1007/s00285-021-01629-8>, PMCID PMC8255057.
