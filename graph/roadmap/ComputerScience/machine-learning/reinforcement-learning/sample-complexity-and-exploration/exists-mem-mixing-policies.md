# Every agent policy in a fixed-sum stochastic game has an adversarial ε-return mixing time

Let $G$ be a fixed-sum stochastic game with finitely many states, agent actions and adversary
actions. For every $\varepsilon > 0$ and every agent policy $\pi$ there is $T \ge 1$ with
$\pi \in \Pi(\varepsilon, T)$: for every start state $s$, every adversary policy $\rho$ and every
$t \ge T$, $U(s, \pi, \rho, t) > U(\pi) - \varepsilon$. So the least such $T$, the adversarial
$\varepsilon$-return mixing time `returnMixingTime` of $\pi$, exists.

## Sources

- Brafman and Tennenholtz (2002), Section 2.2, p. 217, defines $\Pi(\varepsilon, T)$ and the mixing time as the smallest such $T$; the source does not show that one exists.
