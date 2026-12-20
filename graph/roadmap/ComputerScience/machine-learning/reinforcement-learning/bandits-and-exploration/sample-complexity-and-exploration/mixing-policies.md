# Fixed-sum stochastic game policies with adversarial ε-return mixing time at most T

Let
$G$ be a fixed-sum stochastic game with finitely many states, agent actions and adversary actions.
For $\varepsilon \in \mathbb{R}$ and $T \ge 1$, the set $\Pi(\varepsilon, T)$ consists of the agent
policies $\pi$ such that for every start state $s$, every adversary policy $\rho$ and every
$t \ge T$, $U(s, \pi, \rho, t) > U(\pi) - \varepsilon$, where $U(s, \pi, \rho, t)$ is the
$t$-step value `averageValue` and $U(\pi)$ the value `value`.

## Sources

- Brafman and Tennenholtz (2002), Section 2.2, p. 217, for $\varepsilon > 0$.
