# Unnormalized discounted visitation frequency of a stochastic policy

Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, real rewards and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$, let $\mu : S \to \mathbb{R}$ be initial state weights and let $\pi$ be a
stochastic policy. The unnormalized discounted visitation frequency of $\pi$ from $\mu$ at a state
$s$ is

$$\rho_\pi(s) = (1-\gamma)^{-1} \sum_{s_0 \in S} \mu(s_0)\, d^\pi_{s_0}(s),$$

where $d^\pi_{s_0}(s) = (1-\gamma) \sum_{t \ge 0} \gamma^t \Pr^\pi(s_t = s \mid s_0)$ is the
normalized discounted state occupancy of $\pi$ from $s_0$ (`occupancy`).

## Sources

- J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, arXiv:1502.05477v5, Section 2, which writes the unnormalized discounted visitation frequencies as $\rho_\pi(s) = P(s_0 = s) + \gamma P(s_1 = s) + \gamma^2 P(s_2 = s) + \cdots$ for $s_0 \sim \rho_0$ and actions chosen by $\pi$.
