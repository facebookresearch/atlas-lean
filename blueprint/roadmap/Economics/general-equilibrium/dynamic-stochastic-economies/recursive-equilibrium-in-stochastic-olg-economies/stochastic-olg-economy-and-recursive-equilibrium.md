# Stochastic OLG economy and recursive equilibrium

Time is $t = 0, 1, 2, \dots$, and one of $S > 1$ states is realized each period; the states follow a time-homogeneous first-order Markov chain with $S \times S$ transition matrix $\pi$ with nonnegative entries and rows summing to one and a given initial state. In each period $H \ge 1$ individuals enter, and each individual $h$ lives for $G + 1 \ge 2$ periods, at ages $a = 0, \dots, G$. There are $C \ge 1$ commodities, consumed in bundles $x \in \mathbb{R}^C_{++}$. Individual $h$ has discounted, time-separable expected utility with discount factor $\delta \in (0, 1]$ and an age-, time- and state-invariant Bernoulli utility $u^h : \mathbb{R}^C_{++} \to \mathbb{R}$, twice continuously differentiable, differentiably strictly increasing and strictly concave (negative definite Hessian), with $\|Du^h(x)\| \to \infty$ as a coordinate of $x$ tends to $0$. Endowments $e^{ha}_s \in \mathbb{R}^C_{++}$ depend on the current state $s$ only.

Each period there are competitive spot markets for the commodities, with prices $p_t \in \mathbb{R}^C_{++}$ normalized by $p_{1,t} = 1$, and markets for $S$ one-period securities in zero net supply, with prices $q_t \in \mathbb{R}^S$ and payoffs $d_{s_t} \in \mathbb{R}^S$ in the first commodity, forming a full-rank $S \times S$ matrix $D$; write $\psi_t = (p_t, q_t)$. The portfolio of an individual of age $a$ is $\theta^{ha}_t \in \mathbb{R}^S$, with $\theta^{h,-1} = \theta^{hG} = 0$; write $w^{ha}$ for her current financial wealth, with $w^{h0}=0$; and $\lambda^{ha}_t$ is her marginal utility of income.

Let $Z$ be the supplied state space. A state $z$ specifies a shock $s$, a wealth profile $w$, and current values of $x,\theta,\lambda,p,q$. Write $T(z,s')$ for the successor indexed by next shock $s'$. At **every** $z\in Z$, whether reached from the initial state or not, require the following equations. Here $t$ denotes the current state, and $\mathbb E_t$ sums the successor values at $T(z,s')$ with weights $\pi(s,s')$:

- _(optimality)_ for all $h$: $Du^h(x^{ha}_t) - \lambda^{ha}_t p_t = 0$ for all $a$;

    $$-\lambda^{ha}_t q_t + \delta\, \mathbb E_t\bigl(\lambda^{h(a+1)}_{t+1} d_{t+1}\bigr) = 0$$

    for $a < G$; and

    $$\psi_t \cdot \bigl(x^{ha}_t - e^{ha}_t, \theta^{ha}_t\bigr) = w^{ha}_t$$

    for all $a$;

- _(market clearing)_ $\sum_{h, a} \bigl(x^{ha}_t - e^{ha}_t, \theta^{ha}_t\bigr) = 0$.

At the designated initial state $z_0$, the shock and wealth equal the prescribed initial shock and wealth profile. For every $z\in Z$ and every next shock $s'$, the shock at $T(z,s')$ is $s'$ and, for $a>0$, $w^{ha}(T(z,s'))=d_{s'}\cdot\theta^{h(a-1)}(z)$. A *recursive equilibrium* satisfies all these conditions and has $T(z,\cdot)=T(\hat z,\cdot)$ whenever $z$ and $\hat z$ have the same current shock and the same wealth profile.

## Sources

- A. Citanna and P. Siconolfi, "Recursive equilibrium in stochastic overlapping-generations economies", *Econometrica* 78(1):309–347, 2010, <https://doi.org/10.3982/ECTA7219>: Section 2 (the stationary OLG economy, securities, the shock process and the space of economies) and Section 3 (state spaces and spotless transitions, Conditions H and M, competitive, simple Markov and recursive equilibrium, Theorem 1). Its definition (page 316) requires $T(s^t, \zeta, z_0) = T(\hat s^t, \hat\zeta, \hat z_0)$ whenever $(s_t, w^{ha}) = (\hat s_t, \hat w^{ha})$ for all $h, a$, with $s_t$ the current shock, of a simple Markov equilibrium, and notes that the endogenous state of a recursive equilibrium is the wealth distribution alone.
