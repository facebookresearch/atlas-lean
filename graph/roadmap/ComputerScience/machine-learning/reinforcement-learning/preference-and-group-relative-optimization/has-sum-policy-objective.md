# Return of a stochastic policy as a discounted series of state rewards

Let $M$ be a Markov
decision process with a finite set of states $S$, a finite set of actions $A$, a real
reward $r(s)$ of the state alone (the reward of every action $a$ in $s$ is $r(s)$) and transition
probabilities $P(s, a, s')$ that are nonnegative and sum to $1$ over $s'$, let $0 \le \gamma < 1$,
let $\mu : S \to \mathbb{R}$ be initial state weights, let $\pi$ be a stochastic policy and let
$P^\pi(s, s') = \sum_a \pi(a \mid s) P(s, a, s')$ be the transition matrix of the chain it induces
(`policyKernel`). Then the series
$\sum_{t \ge 0} \gamma^t \sum_{s \in S} \bigl(\sum_{s_0 \in S} \mu(s_0) (P^\pi)^t(s_0, s)\bigr)
r(s)$ is absolutely convergent and its sum is the return
$\eta(\pi) = \sum_{s_0} \mu(s_0) V_\pi(s_0)$ (`policyObjective`). For a probability vector $\mu$,
the term of index $t$ is $\gamma^t$ times the expected reward $\mathbb{E}[r(s_t)]$ in the chain
$P^\pi$ started from the law $\mu$.

## Sources

- J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, arXiv:1502.05477v5, Section 2, which defines $\eta(\pi) = \mathbb{E}\bigl[\sum_{t \ge 0} \gamma^t r(s_t)\bigr]$ for $s_0 \sim \rho_0$, $a_t \sim \pi(\cdot \mid s_t)$ and $s_{t+1} \sim P(\cdot \mid s_t, a_t)$.
