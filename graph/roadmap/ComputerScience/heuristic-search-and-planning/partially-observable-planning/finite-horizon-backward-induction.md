# Finite-horizon backward induction

Let a finite [Markov decision process](../value-iteration/mdp.md) have states $S$, a finite nonempty set $A$ of actions, transition probabilities $P(s' \mid s, a)$ and rewards $r(s, a) \in [0, 1]$, and fix a horizon $H \ge 1$. Define $Q_H(s, a) = 0$ and, for $h = H - 1, \dots, 0$,

$$Q_h(s, a) = r(s, a) + \sum_{s' \in S} P(s' \mid s, a) \max_{a' \in A} Q_{h+1}(s', a').$$

Then the deterministic Markov policy that at step $h$ in state $s$ takes an action maximizing $Q_h(s, \cdot)$, with ties broken arbitrarily, maximizes the expected total reward $\mathbb{E}\bigl[\sum_{t=0}^{H-1} r(S_t, A_t)\bigr]$ from every initial state over all [history-dependent randomized policies](../markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md).

## Depends on

- [Markov decision process](../value-iteration/mdp.md)
- [History-dependent randomized policies and trajectory laws](../markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Sources

- A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*, working draft of June 27, 2026, <https://rltheorybook.github.io/rltheorybook_ABJKS.pdf>: Section 1.2, pp. 9–10 (finite-horizon MDPs with time-dependent transitions and rewards in $[0, 1]$, policies that choose "at each time $h$, a distribution over actions conditioned on the observed history up to time $h$", and Theorem 1.9, which shows that a policy taking at each step an action maximizing $Q^\star_h$ is optimal over all "possibly non-stationary and randomized" policies), here with transitions and rewards that do not depend on the step, and Section 1.3.3, p. 15 (the recursion (1.8) computes $Q^\star_h$ by backward induction).
