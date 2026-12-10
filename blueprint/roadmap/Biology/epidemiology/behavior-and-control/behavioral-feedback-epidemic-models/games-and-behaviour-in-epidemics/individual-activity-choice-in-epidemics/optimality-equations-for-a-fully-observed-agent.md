# Optimality equations for a fully observed agent

This page concerns a single rational agent in an epidemic who chooses its activity level and observes its own epidemiological state. It asks what the optimal activity and the value function are in each state, and which equation the value function of a susceptible agent satisfies.

**Model.** A single agent's epidemiological state $X_t \in \{s, a, i, r, d\}$ (susceptible, asymptomatic infectious, symptomatic infectious, recovered, dead) is a continuous-time Markov chain with transitions $a \to i$, $a \to r$, $i \to r$, $i \to d$ at fixed rates $\lambda^{AI}, \lambda^{AR}, \lambda^{IR}, \lambda^{ID}$, and infection rate

$$ \text{rate}[s \to a] = \eta + \lambda^{SA} \beta_t U_t, $$

where $U_t \in [0,1]$ is the agent's activity level, $\eta > 0$ a baseline rate, $\lambda^{SA}$ the transmissibility, and $\beta$, a given deterministic process, measurable with values in $[0,1]$, the average activity of infected agents in the population (the mean-field process). With a discount rate $\gamma > 0$, the agent minimizes the discounted cost $\mathsf{E}\bigl[\int_0^T e^{-\gamma t} c(X_t, U_t)\, dt + e^{-\gamma T} \bar\phi(X_T)\bigr]$ up to the absorption time $T$ in $\{r, d\}$, where the agent bears a health cost $c^h(x)$ per unit time in state $x$, with $c^h(s) = 0$, activity earns an economic reward $\alpha$ per unit time and, in the infectious states, carries an altruistic cost $1$ per unit time, and $\bar\phi(r), \bar\phi(d)$ are given terminal costs; the running cost $c(x, u)$ is the health cost $c^h(x)$ plus $u$ times the altruistic cost minus the reward in state $x$. The value function $v_t(x)$ is the least expected cost from state $x$ at time $t$, with the running and the terminal cost discounted from $t$, by $e^{-\gamma(t' - t)}$ at a time $t' \ge t$ and by $e^{-\gamma(T - t)}$; so $v_t(r) = \bar\phi(r)$ and $v_t(d) = \bar\phi(d)$. When $v_t(a)$, resp. $v_t(i)$, does not depend on $t$, it is written $\bar\phi(a)$, resp. $\bar\phi(i)$. Activities are identified when they agree at almost every time, as in the space $L^2_{\mathcal F}([0, \infty); [0, 1])$, with $\mathcal F$ the filtration of $X$; "the optimal" below is meant in this sense. In the HJB equation below, $d v_t(s)/dt$ is the derivative of $v_t(s)$ in $t$, and $\min_{u \in [0,1]}$ is the minimum, over all activity levels $u$ in $[0,1]$, of the bracketed expression times $u$ that follows it.

**Theorem.** Assume $\alpha < 1$ and the state is fully observed. In states $a$ and $i$ the optimal activity is $0$ and the value function is stationary, $\bar\phi(a) = \dfrac{c^h(a) + \lambda^{AI} \bar\phi(i) + \lambda^{AR} \bar\phi(r)}{\gamma + \lambda^{AI} + \lambda^{AR}}$, $\bar\phi(i) = \dfrac{c^h(i) + \lambda^{IR} \bar\phi(r) + \lambda^{ID} \bar\phi(d)}{\gamma + \lambda^{IR} + \lambda^{ID}}$. In state $s$ the value function solves, in integral form and so at almost every $t$, the HJB equation

$$ -\frac{d v_t(s)}{dt} + (\gamma + \eta)\, v_t(s) = \eta\, \bar\phi(a) + \min_{u \in [0,1]} \Bigl( \lambda^{SA} \beta_t \bigl( \bar\phi(a) - v_t(s) \bigr) - \alpha \Bigr) u. $$

## Expansion

Since the reward $\alpha$ is below the altruistic cost $1$, any infected agent who knows its state prefers isolation, which gives the stationary values in states $a$ and $i$ by first-step analysis. For a susceptible agent the HJB is linear in $u$, so the optimal control is bang-bang: be active exactly when the marginal infection risk $\lambda^{SA} \beta_t (\bar\phi(a) - v_t(s))$ is below the reward $\alpha$.

Derived here, not stated in the source: with the terminal term $e^{-\gamma T}\phi(X_T)$ of the source's value function (2), the value at a terminal state at time $t$ would be $e^{-\gamma t}\bar\phi(r)$, resp. $e^{-\gamma t}\bar\phi(d)$, rather than the source's $\bar\phi(r)$, resp. $\bar\phi(d)$; the stationary values of Table I also need the terminal cost discounted from $t$. For measurable $\beta$, $t \mapsto v_t(s)$ is absolutely continuous and solves the HJB equation above in integral form, hence at almost every $t$.

## Sources

- S. Yagiz Olmez, Shubham Aggarwal, Jin Won Kim, Erik Miehling, Tamer Basar, Matthew West et al., "How does a Rational Agent Act in an Epidemic?", in 2022 IEEE 61st Conference on Decision and Control (CDC) (2022), 5536–5543, <https://doi.org/10.1109/cdc51059.2022.9992844>. Published version of arXiv:2206.02222, cited next; locators there refer to the arXiv version.
- S. Yagiz Olmez, Shubham Aggarwal, Jin Won Kim, Erik Miehling, Tamer Başar, Matthew West, Prashant G. Mehta, "How does a Rational Agent Act in an Epidemic?", arXiv:2206.02222 (v1, 2022): Section III.A, Proposition 1 and Table I. <https://doi.org/10.48550/arXiv.2206.02222>
