# Approximate aggregation of the primary–opportunistic coinfection model

**Full model.** Hosts are susceptible ($S$), primary-infected only ($U$) or coinfected ($V$); the [parameters](parameters.md) are real numbers with $r > 0$, $m > 0$, $0 < a_V < a_U < 1$, $\lambda \ge 0$, $\delta > 0$, $\beta_U, \beta_V, \gamma, \mu_U, \mu_V \ge 0$ and $c_{XY} \ge 0$ for $X, Y \in \{S, U, V\}$. The opportunistic disease is an SIS process with frequency-dependent transmission $\lambda$ and recovery $\delta$ among primary-infected hosts, running on a fast time $\tau$; demography (fertility $r$ reduced by factors $0<a_V<a_U<1$, mortality $m$, competition coefficients $c_{XY}$) and the primary disease (density-dependent transmission $\beta_U,\beta_V$, recovery $\gamma$, extra mortality $\mu_U,\mu_V$) act on the slow time $t=\varepsilon\tau$:

$$
\begin{aligned}
\frac{dS}{d\tau} &= \varepsilon\big[rS + a_UrU + a_VrV - mS - (c_{SS}S+c_{SU}U+c_{SV}V)S - \beta_USU - \beta_VSV + \gamma U\big],\\
\frac{dU}{d\tau} &= -\frac{\lambda UV}{U+V} + \delta V + \varepsilon\big[-mU - (c_{US}S+c_{UU}U+c_{UV}V)U + \beta_USU + \beta_VSV - \gamma U - \mu_UU\big],\\
\frac{dV}{d\tau} &= \frac{\lambda UV}{U+V} - \delta V + \varepsilon\big[-mV - (c_{VS}S+c_{VU}U+c_{VV}V)V - \mu_VV\big].
\end{aligned}
$$

The quotient $\lambda UV/(U+V)$ is read as $0$ when $U + V = 0$; this is the [full field](full-field.md), $\varepsilon$ times the [slow terms](slow-field.md) plus the fast transfers. Let

$$
\nu^* = \begin{cases} 0, & \lambda\le\delta,\\ 1-\delta/\lambda, & \lambda>\delta,\end{cases}
$$

the [fast fraction](fast-fraction.md), and let the [aggregated system](reduced-field.md) for $(S, I)$ on the slow time $t = \varepsilon\tau$ be

$$
\begin{aligned}
\frac{dS}{dt} &= rS + \bar a rI - mS - (c_{SS}S+\bar c_{SI}I)S - \bar\beta SI + \bar\gamma I,\\
\frac{dI}{dt} &= -mI - (\bar c_{IS}S+\bar c_{II}I)I + \bar\beta SI - \bar\gamma I - \bar\mu I,
\end{aligned}
$$

with averaged coefficients $\bar a=(1-\nu^*)a_U+\nu^*a_V$, $\bar c_{SI}=(1-\nu^*)c_{SU}+\nu^*c_{SV}$, $\bar c_{IS}=(1-\nu^*)c_{US}+\nu^*c_{VS}$, $\bar c_{II}=(1-\nu^*)^2c_{UU}+(1-\nu^*)\nu^*(c_{UV}+c_{VU})+(\nu^*)^2c_{VV}$, $\bar\beta=(1-\nu^*)\beta_U+\nu^*\beta_V$, $\bar\gamma=(1-\nu^*)\gamma$ and $\bar\mu=(1-\nu^*)\mu_U+\nu^*\mu_V$.

**Theorem.**

1. (Fast equilibrium.) For every $I > 0$ and every [solution](../../sir-seir-and-sis-models/sis-epidemic-model/is-solution.md) $(U, V)$ of the closed-population SIS system with transmission rate $\lambda$, recovery rate $\delta$ and population size $I$ such that $U(0) + V(0) = I$, $U(0) \ge 0$ and $V(0) > 0$: for every $\tau \ge 0$, $U(\tau) + V(\tau) = I$ and $\frac{dV}{d\tau} = \frac{\lambda(I-V)V}{I} - \delta V$, and $V(\tau) \to \nu^* I$ as $\tau \to \infty$.
2. (Slow variables.) At every state and for every $\varepsilon$, the components of the full field for $S$ and for $I = U + V$ are $\varepsilon$ times those of the slow terms: the fast transfers cancel. Hence, for $\varepsilon > 0$ and every real trajectory $z:\mathbb R\to\mathbb R^3$ satisfying the full equations with ordinary derivatives at all $\tau\ge 0$, the functions $t \mapsto S(t/\varepsilon)$ and $t \mapsto (U+V)(t/\varepsilon)$ have, at every $t \ge 0$, derivatives equal to the slow terms for $S$ and for $U + V$ at time $t/\varepsilon$.
3. (Aggregation.) For every $(S, I)$ with $I > 0$, the [lifted state](lift-state.md) $(S, (1-\nu^*)I, \nu^*I)$ is an equilibrium of the fast transfers (the full field at $\varepsilon = 0$), and the slow terms for $S$ and $U + V$ at the lifted state are the right-hand sides of the aggregated system.
4. (Persistence of stable equilibria.) Let $(S^*, I^*)$ be an equilibrium of the aggregated system with $S^* \ge 0$ and $I^* > 0$ at which the aggregated field has a Jacobian whose eigenvalues all have negative real part. Then for every $\eta > 0$ there is $\varepsilon_0 > 0$ such that for every $0 < \varepsilon < \varepsilon_0$ the full system has an equilibrium $E$ with nonnegative coordinates, positive $U + V$ and distance less than $\eta$ (maximum norm) from $(S^*, (1-\nu^*)I^*, \nu^*I^*)$ that is [asymptotically stable](is-asymptotically-stable.md): each real state in a sufficiently small open ball about $E$ starts at least one solution on $[0,\infty)$. For each tolerance there is a neighbourhood such that every forward solution starting there stays within the tolerance for all forward times; in another neighbourhood every forward solution converges to $E$. These neighbourhoods are in the full state space, not restricted to nonnegative initial states.

## Sources

- M. Marvá, E. Venturino, R. Bravo de la Parra, *A time scales approach to coinfection by opportunistic diseases*, arXiv:1403.3517 (2014). <https://doi.org/10.48550/arXiv.1403.3517> — Section 2 (primary and opportunistic submodels, full two-time-scale model and its reduction, equations for the fast equilibrium and the aggregated coefficients). Published version: Journal of Applied Mathematics 2015 (2015), 1–10, <https://doi.org/10.1155/2015/275485>; locators above refer to the arXiv version.
