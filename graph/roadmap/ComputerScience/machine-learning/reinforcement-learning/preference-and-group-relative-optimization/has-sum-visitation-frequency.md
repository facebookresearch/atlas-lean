# Discounted visitation frequency of a stochastic policy as a series

Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, real rewards and
transition probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let
$0 \le \gamma < 1$, let $\mu : S \to \mathbb{R}$ be initial state weights, let $\pi$ be a
stochastic policy and let $P^\pi(s, s') = \sum_a \pi(a \mid s) P(s, a, s')$ be the transition
matrix of the chain it induces (`policyKernel`). Then for every state $s$ the series
$\sum_{t \ge 0} \gamma^t \sum_{s_0 \in S} \mu(s_0) (P^\pi)^t(s_0, s)$ is absolutely convergent and
its sum is the unnormalized discounted visitation frequency $\rho_\pi(s)$
(`visitationFrequency`). For a probability vector $\mu$, $\sum_{s_0} \mu(s_0) (P^\pi)^t(s_0, s)$ is
the probability that $s_t = s$ in the chain $P^\pi$ started from the law $\mu$.

## Sources

- J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, arXiv:1502.05477v5, Section 2, which defines $\rho_\pi(s) = P(s_0 = s) + \gamma P(s_1 = s) + \gamma^2 P(s_2 = s) + \cdots$ for $s_0 \sim \rho_0$.
