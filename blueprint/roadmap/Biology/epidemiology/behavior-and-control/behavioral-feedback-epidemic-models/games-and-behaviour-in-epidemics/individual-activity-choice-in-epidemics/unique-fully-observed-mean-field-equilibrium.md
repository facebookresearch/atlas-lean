# Unique fully observed mean-field equilibrium

This page concerns a large population of fully observed agents, each choosing its activity against the average activity of infected agents that the population itself produces. It asks which mean-field processes are consistent with every agent acting optimally.

**Model.** A single agent's epidemiological state $X_t \in \{s, a, i, r, d\}$ (susceptible, asymptomatic infectious, symptomatic infectious, recovered, dead) is a continuous-time Markov chain with transitions $a \to i$, $a \to r$, $i \to r$, $i \to d$ at fixed rates $\lambda^{AI}, \lambda^{AR}, \lambda^{IR}, \lambda^{ID}$, and infection rate

$$ \text{rate}[s \to a] = \eta + \lambda^{SA} \beta_t U_t, $$

where $U_t \in [0,1]$ is the agent's activity level, $\eta > 0$ a baseline rate, $\lambda^{SA}$ the transmissibility, and $\beta$, measurable with values in $[0,1]$, the average activity of infected agents in the population (the mean-field process, $\beta_t = \sum_\theta p(\theta) \sum_{x \in \{a,i\}} \int_0^1 u\, \rho_t(x,u;\theta)\, du$). In the population, each agent has an attribute $\theta$, with probability mass function $p$, on which the rates $\lambda^{AI}, \lambda^{AR}, \lambda^{IR}, \lambda^{ID}$ may depend, and $\rho_t(x,u;\theta)$ is the joint law of the state and the activity $(X_t,U_t)$ at time $t$ given $\theta$. With a discount rate $\gamma > 0$, the agent minimizes the discounted cost $J(U;\beta) = \mathsf{E}\bigl[\int_0^T e^{-\gamma t} c(X_t, U_t)\, dt + e^{-\gamma T} \bar\phi(X_T)\bigr]$ up to the absorption time $T$ in $\{r, d\}$, where the agent bears a health cost $c^h(x)$ per unit time in state $x$, with $c^h(s) = 0$, activity earns an economic reward $\alpha$ per unit time and, in the infectious states, carries an altruistic cost $1$ per unit time, and $\bar\phi(r), \bar\phi(d)$ are given terminal costs; the running cost $c(x, u)$ is the health cost $c^h(x)$ plus $u$ times the altruistic cost minus the reward in state $x$. Activities and mean-field processes are identified when they agree at almost every time, as in the spaces $\mathcal U = L^2_{\mathcal F}([0, \infty); [0, 1])$, with $\mathcal F$ the filtration of $X$, and $\mathcal M = L^2([0, \infty); [0, 1])$; "unique" below is meant in this sense. The best-response map sends $\beta$ to the optimal controls $\Psi(\beta) = \arg\min_{U \in \mathcal U} J(U;\beta)$, and the map $\Xi$ sends the controls that the agents play to the mean-field process of the population, given by the formula above; a mean-field equilibrium is a fixed point $\beta$ with $\Xi(\Psi(\beta)) = \beta$.

**Theorem.** Assume $\alpha < 1$. In the mean-field game where every agent is fully observed, the unique mean-field equilibrium in $\mathcal M$, a fixed point $\beta$ of the best-response map, the mean-field process of the population when every agent plays an optimal control against $\beta$ (Definition 1), is $\beta = 0$, that is, $\beta_t = 0$ for almost every $t \ge 0$.

## Expansion

Since the reward $\alpha$ is below the altruistic cost $1$, any infected agent who knows its state prefers isolation. With full observation every infected agent isolates, so the average activity of infected agents is zero at almost every time, and this is the only fixed point of the best-response map. Partial observation of the asymptomatic state breaks this conclusion.

Derived here, not stated in the source: elements of $\mathcal M$ are equal when they agree almost everywhere, and changing a feedback law on a null set of times changes the joint law $\rho_t(x,u;\theta)$ only at those times, and no state law $\rho_t(x;\theta)$ and no cost, so an equilibrium's $\beta_t$ can be nonzero on a null set of times.

## Sources

- S. Yagiz Olmez, Shubham Aggarwal, Jin Won Kim, Erik Miehling, Tamer Basar, Matthew West et al., "How does a Rational Agent Act in an Epidemic?", in 2022 IEEE 61st Conference on Decision and Control (CDC) (2022), 5536–5543, <https://doi.org/10.1109/cdc51059.2022.9992844>. Published version of arXiv:2206.02222, cited next; locators there refer to the arXiv version.
- S. Yagiz Olmez, Shubham Aggarwal, Jin Won Kim, Erik Miehling, Tamer Başar, Matthew West, Prashant G. Mehta, "How does a Rational Agent Act in an Epidemic?", arXiv:2206.02222 (v1, 2022): Section V, Definition 1, and Section V.A, Proposition 6. <https://doi.org/10.48550/arXiv.2206.02222>
