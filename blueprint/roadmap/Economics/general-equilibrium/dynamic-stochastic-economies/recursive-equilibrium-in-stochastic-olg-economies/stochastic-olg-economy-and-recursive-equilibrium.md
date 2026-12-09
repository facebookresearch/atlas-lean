# Stochastic OLG economy and recursive equilibrium

Time is `$t = 0, 1, 2, \dots$`, and one of `$S > 1$` states is realized each period; the states follow a time-homogeneous first-order Markov chain with `$S \times S$` transition matrix `$\pi$` with nonnegative entries and rows summing to one and a given initial state. In each period `$H \ge 1$` individuals enter, and each individual `$h$` lives for `$G + 1 \ge 2$` periods, at ages `$a = 0, \dots, G$`. There are `$C \ge 1$` commodities, consumed in bundles `$x \in \mathbb{R}^C_{++}$`. Individual `$h$` has discounted, time-separable expected utility with discount factor `$\delta \in (0, 1]$` and an age-, time- and state-invariant Bernoulli utility `$u^h : \mathbb{R}^C_{++} \to \mathbb{R}$`, twice continuously differentiable, differentiably strictly increasing and strictly concave (negative definite Hessian), with `$\|Du^h(x)\| \to \infty$` as a coordinate of `$x$` tends to `$0$`. Endowments `$e^{ha}_s \in \mathbb{R}^C_{++}$` depend on the current state `$s$` only.

Each period there are competitive spot markets for the commodities, with prices `$p_t \in \mathbb{R}^C_{++}$` normalized by `$p_{1,t} = 1$`, and markets for `$S$` one-period securities in zero net supply, with prices `$q_t \in \mathbb{R}^S$` and payoffs `$d_{s_t} \in \mathbb{R}^S$` in the first commodity, forming a full-rank `$S \times S$` matrix `$D$`; write `$\psi_t = (p_t, q_t)$`. The portfolio of an individual of age `$a$` is `$\theta^{ha}_t \in \mathbb{R}^S$`, with `$\theta^{h,-1} = \theta^{hG} = 0$`; her financial wealth is `$w^{ha}_t = d_t \theta^{h(a-1)}_{t-1}$`, with `$w^{h0}_t = 0$`; and `$\lambda^{ha}_t$` is her marginal utility of income.

A process of consumptions, portfolios, marginal utilities and prices, adapted to the shock histories, is a _competitive equilibrium_ from given initial conditions if, almost surely and at every `$t$`:

- _(optimality)_ for all `$h$`: `$Du^h(x^{ha}_t) - \lambda^{ha}_t p_t = 0$` for all `$a$`;

$$-\lambda^{ha}_t q_t + \delta\, \mathbb E_t\bigl(\lambda^{h(a+1)}_{t+1} d_{t+1}\bigr) = 0$$

for `$a < G$`; and

$$\psi_t \cdot \bigl(x^{ha}_t - e^{ha}_t, \theta^{ha}_t\bigr) = d_t \theta^{h(a-1)}_{t-1}$$

for all `$a$`;

- _(market clearing)_ `$\sum_{h, a} \bigl(x^{ha}_t - e^{ha}_t, \theta^{ha}_t\bigr) = 0$`.

The source generates such processes from a state space `$Z$`, whose elements record a shock history, the current wealth distribution and endogenous variables, and the initial condition, together with a deterministic transition map that gives the next state for each next shock. In the Lean formalization, each state records the current shock `$s$`, the current wealth distribution `$(w^{ha})_{h,a}$` and the endogenous variables, a designated state `$z_0$` carries the initial condition with current shock the given initial state, and the next state's current shock is the realized next shock. A _recursive equilibrium_ is a family of competitive equilibria generated in this way whose transition takes the same value at any two states with the same current shock `$s_t$` and the same wealth distribution `$(w^{ha})_{h, a}$`. The source describes the notion as stationary and time-homogeneous.

## Sources

- A. Citanna and P. Siconolfi, "Recursive equilibrium in stochastic overlapping-generations economies", *Econometrica* 78(1):309–347, 2010, <https://doi.org/10.3982/ECTA7219>: Section 2 (the stationary OLG economy, securities, the shock process and the space of economies) and Section 3 (state spaces and spotless transitions, Conditions H and M, competitive, simple Markov and recursive equilibrium, Theorem 1). Its definition (page 316) requires $T(s^t, \zeta, z_0) = T(\hat s^t, \hat\zeta, \hat z_0)$ whenever $(s_t, w^{ha}) = (\hat s_t, \hat w^{ha})$ for all $h, a$, with $s_t$ the current shock, of a simple Markov equilibrium, and notes that the endogenous state of a recursive equilibrium is the wealth distribution alone.
