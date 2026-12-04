# Critical transmission level for a rational susceptible agent

**Model.** A single agent's epidemiological state $X_t \in \{s, a, i, r, d\}$ (susceptible, asymptomatic infectious, symptomatic infectious, recovered, dead) is a continuous-time Markov chain with transitions $a \to i$, $a \to r$, $i \to r$, $i \to d$ at fixed rates $\lambda^{AI}, \lambda^{AR}, \lambda^{IR}, \lambda^{ID}$, and infection rate

$$ \text{rate}[s \to a] = \eta + \lambda^{SA} \beta_t U_t, $$

where $U_t \in [0,1]$ is the agent's activity level, $\eta > 0$ a baseline rate, $\lambda^{SA}$ the transmissibility, and $\beta_t \in [0,1]$ the average activity of infected agents in the population (the mean-field process, $\beta_t = \sum_\theta p(\theta) \sum_{x \in \{a,i\}} \int_0^1 u\, \rho_t(x,u;\theta)\, du$). With a discount rate $\gamma > 0$, the agent minimizes the discounted cost $\mathsf{E}\bigl[\int_0^T e^{-\gamma t} c(X_t, U_t)\, dt + e^{-\gamma T} \bar\phi(X_T)\bigr]$ up to the absorption time $T$ in $\{r, d\}$, where the agent bears a health cost $c^h(x)$ per unit time in state $x$, with $c^h(s) = 0$, activity earns an economic reward $\alpha$ per unit time and, in the infectious states, carries an altruistic cost $1$ per unit time, and $\bar\phi(r), \bar\phi(d)$ are given terminal costs. The value function $v_t(x)$ is the least expected cost from state $x$ at time $t$, with the running and the terminal cost discounted from $t$, by $e^{-\gamma(s - t)}$ and $e^{-\gamma(T - t)}$; so $v_t(r) = \bar\phi(r)$ and $v_t(d) = \bar\phi(d)$.

**Theorem.** Assume $\alpha < 1$ and the state is fully observed.

1. (Proposition 1) In states $a$ and $i$ the optimal activity is $0$ and the value function is stationary, $\bar\phi(a) = \dfrac{c^h(a) + \lambda^{AI} \bar\phi(i) + \lambda^{AR} \bar\phi(r)}{\gamma + \lambda^{AI} + \lambda^{AR}}$, $\bar\phi(i) = \dfrac{c^h(i) + \lambda^{IR} \bar\phi(r) + \lambda^{ID} \bar\phi(d)}{\gamma + \lambda^{IR} + \lambda^{ID}}$. In state $s$ the value function solves, in integral form and so at almost every $t$, the HJB equation

    $$ -\frac{d v_t(s)}{dt} + (\gamma + \eta)\, v_t(s) = \eta\, \bar\phi(a) + \min_{u \in [0,1]} \Bigl( \lambda^{SA} \beta_t \bigl( \bar\phi(a) - v_t(s) \bigr) - \alpha \Bigr) u. $$

2. (Proposition 3) Suppose $\lambda^{SA} > 0$, $\bar\phi(a) > 0$ and $\beta_t \equiv \bar\beta$. Set

    $$ \bar\beta^{\mathrm{crit}} = \frac{\alpha}{\lambda^{SA} \bar\phi(a)} \Bigl( 1 + \frac{\eta}{\gamma} \Bigr). $$

    If $\bar\beta < \bar\beta^{\mathrm{crit}}$, the optimal susceptible policy is $U \equiv 1$ with $v(s) = \dfrac{(\lambda^{SA} \bar\beta + \eta) \bar\phi(a) - \alpha}{\lambda^{SA} \bar\beta + \gamma + \eta}$; if $\bar\beta > \bar\beta^{\mathrm{crit}}$, it is $U \equiv 0$ with $v(s) = \dfrac{\eta}{\gamma + \eta} \bar\phi(a)$. At $\bar\beta = \bar\beta^{\mathrm{crit}}$, $U \equiv 0$ is an optimal policy and $v(s) = \dfrac{\eta}{\gamma + \eta} \bar\phi(a)$.

3. (Proposition 6) In the mean-field game where every agent is fully observed, the unique mean-field equilibrium in $\mathcal M = L^2([0, \infty); [0, 1])$ is $\beta = 0$, that is, $\beta_t = 0$ for almost every $t \ge 0$.

## Remarks

The discount is the source's: "where $\gamma > 0$ is a discounting rate" (Section II.A). Its mean-field process lies in "$\mathcal{M} = L^2([0, \infty); [0, 1])$" (Section II.C), and its Proposition 6 states "$\beta_t = 0 \quad \forall \ t \ge 0$" (Section V.A); read pointwise, as uniqueness of $\beta$, this fails, see the Expansion.

The source leaves implicit $\lambda^{SA} > 0$, which its "$\bar{\beta}^{\text{crit}} := \frac{\alpha}{\lambda^{SA}\bar{\phi}(\mathbf{a})} \left(1 + \frac{\eta}{\gamma}\right)$" presupposes (Proposition 3, Section IV.A), and $c^h(s) = 0$: its cost is "$c(x, u) = c^{\text{h}}(x) + (c^{\text{a}}(x) - r(x)) u$" (Section II.A), while the HJB equation of its Proposition 1 has no $c^h(s)$ term (Section III.A). Its Proposition 3 assumes "$\bar{\phi}(\mathbf{i}) > 0$", while its threshold divides by $\bar\phi(a)$; see the Expansion.

The source's Proposition 3 states "2) If $\bar{\beta} \ge \bar{\beta}^{\text{crit}}$, then the optimal control $U_t^{\text{opt}} = \psi_t(s) = 0$" (Section IV.A), and its proof checks only $\bar\beta < \bar\beta^{\mathrm{crit}}$ and $\bar\beta > \bar\beta^{\mathrm{crit}}$ (Appendix A); at $\bar\beta = \bar\beta^{\mathrm{crit}}$ this fails, see the Expansion. Its value function (2) prints the terminal term as $e^{-\gamma T} \phi(X_T)$ (Section III.A), while it gives $v_t(\mathbf{d}) = \bar{\phi}(\mathbf{d})$ and $v_t(\mathbf{r}) = \bar{\phi}(\mathbf{r})$ and the stationary values of Table I; read literally, (2) fails, see the Expansion.

## Expansion

Since the reward $\alpha$ is below the altruistic cost $1$, any infected agent who knows its state prefers isolation, which gives the stationary values in states $a$ and $i$ by first-step analysis. For a susceptible agent the HJB is linear in $u$, so the optimal control is bang-bang: be active exactly when the marginal infection risk $\lambda^{SA} \bar\beta (\bar\phi(a) - v(s))$ is below the reward $\alpha$. In the stationary case one solves for $v(s)$ under each policy and checks self-consistency; the switch occurs at $\lambda^{SA} \bar\beta\, \gamma \bar\phi(a) / (\gamma + \eta) = \alpha$, which is $\bar\beta = \bar\beta^{\mathrm{crit}}$. With full observation every infected agent isolates, so the average activity of infected agents is identically zero, and this is the only fixed point of the best-response map. Partial observation of the asymptomatic state breaks this conclusion.

Derived here, not stated in the source: at $\bar\beta = \bar\beta^{\mathrm{crit}}$ the optimal susceptible policy is not unique. With $v_0 = \eta\bar\phi(a)/(\gamma + \eta)$ and $M = \lambda^{SA}\bar\beta(\bar\phi(a) - v_0) - \alpha$, every control that isolates in states $a$ and $i$ has, from state $s$, the cost $J(U) = v_0 + \mathsf{E}\int_0^\tau e^{-\gamma t} U_t M\, dt$, where $\tau$ is the time the agent leaves $s$, since $\eta(\bar\phi(a) - v_0) = \gamma v_0$. At $\bar\beta = \bar\beta^{\mathrm{crit}}$, $M = 0$, so every such control is optimal, for instance $U_t = 1_{t < 1}$. Exactly: with $\eta = \gamma = \lambda^{SA} = \lambda^{AI} = \lambda^{IR} = 1$, $\lambda^{AR} = \lambda^{ID} = 0$, $c^h(a) = 0$, $c^h(i) = 1$ and $\bar\phi(r) = \bar\phi(d) = 0$, one has $\bar\phi(i) = \tfrac12$ and $\bar\phi(a) = \tfrac14$, and with $\alpha = \tfrac1{16}$, $\bar\beta^{\mathrm{crit}} = \tfrac12$; at $\bar\beta = \tfrac12$, both $U \equiv 0$ and $U \equiv 1$ give $v(s) = \tfrac18$. At $\lambda^{SA} = 0$, $\bar\beta^{\mathrm{crit}}$ is not defined.

Derived here, not stated in the source: the source's $\bar\phi(i) > 0$ gives $\bar\phi(a) > 0$ when $\lambda^{AI} > 0$, $c^h(a) \ge 0$ and $\bar\phi(r) \ge 0$, but not in general; with $\lambda^{AI} = 0$, $c^h(a) = 0$ and $\bar\phi(r) = 0$, $\bar\phi(a) = 0$. With the terminal term $e^{-\gamma T}\phi(X_T)$ of the source's (2), the value at a terminal state at time $t$ would be $e^{-\gamma t}\bar\phi(r)$, resp. $e^{-\gamma t}\bar\phi(d)$, rather than the source's $\bar\phi(r)$, resp. $\bar\phi(d)$; the stationary values of Table I also need the terminal cost discounted from $t$.

Derived here, not stated in the source: elements of $\mathcal M$ are equal when they agree almost everywhere, and changing a feedback law on a null set of times changes no state–activity law and no cost, so an equilibrium's $\beta_t$ can be nonzero on a null set of times; and for measurable $\beta$, $t \mapsto v_t(s)$ is absolutely continuous and solves the HJB equation of item 1 in integral form, hence at almost every $t$.

## Sources

- S. Yagiz Olmez, Shubham Aggarwal, Jin Won Kim, Erik Miehling, Tamer Basar, Matthew West et al., "How does a Rational Agent Act in an Epidemic?", in 2022 IEEE 61st Conference on Decision and Control (CDC) (2022), 5536–5543, <https://doi.org/10.1109/cdc51059.2022.9992844>. Published version of arXiv:2206.02222, cited next; locators there refer to the arXiv version.
- S. Yagiz Olmez, Shubham Aggarwal, Jin Won Kim, Erik Miehling, Tamer Başar, Matthew West, Prashant G. Mehta, "How does a Rational Agent Act in an Epidemic?", arXiv:2206.02222 (v1, 2022): Section II.A (the model, its cost and its discount), Section II.C (the space $\mathcal M$), Section III.A (the value function (2), Proposition 1 and Table I), Section IV.A (Proposition 3) with its proof in Appendix A, and Section V.A (Definition 1 and Proposition 6). <https://doi.org/10.48550/arXiv.2206.02222>
