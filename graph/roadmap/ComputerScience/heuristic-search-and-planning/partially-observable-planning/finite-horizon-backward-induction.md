# Finite-horizon backward induction

Let a finite [Markov decision process](../value-iteration/mdp.md) have states $S$, a finite nonempty set $A$ of actions, every action available in every state, [stochastic](../value-iteration/stochastic.md) transition probabilities $P(s' \mid s, a)$ (nonnegative and summing to $1$ over $s'$) and rewards $r(s, a) \in [0, 1]$, and fix a horizon $H \ge 1$. Define, indexing by the time $h$ (with $H - h$ steps to go), $Q_H(s, a) = 0$ and, for $h = H - 1, \dots, 0$,

$$Q_h(s, a) = r(s, a) + \sum_{s' \in S} P(s' \mid s, a) \max_{a' \in A} Q_{h+1}(s', a'),$$

so that $\max_{a \in A} Q_h(s, a)$ is the $(H - h)$-step [finite-horizon value](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-value.md) of $s$ with discount $\gamma = 1$. Let $\pi^\star$ be the deterministic Markov policy that at time $h$ in state $s$ takes an action maximizing $Q_h(s, \cdot)$, with ties broken arbitrarily, that is, the [backward-recursion greedy policy](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-greedy.md) with $H - h$ steps to go, read as the [history-dependent randomized policy](../markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md) that puts mass $1$ on that action after any history of length $h$ ending in $s$. Then, for every initial state $s$, $\pi^\star$ maximizes the expected total reward $\mathbb{E}\bigl[\sum_{t=0}^{H-1} r(s_t, a_t)\bigr]$, the expectation taken under the trajectory law from $s_0 = s$, over all history-dependent randomized policies, and this maximum equals $\max_{a \in A} Q_0(s, a)$; so the supremum of the expected total reward over history-dependent randomized policies is $\max_{a \in A} Q_0(s, a)$ and is attained.

## Depends on

- [Markov decision process](../value-iteration/mdp.md)
- [Stochastic Markov decision process](../value-iteration/stochastic.md)
- [Finite-horizon value](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-value.md)
- [Finite Horizon Greedy](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-greedy.md)
- [History-dependent randomized policies and trajectory laws](../markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

- [Backward recursion attains the finite-horizon value](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-greedy-value.md)
- [Backward-recursion value dominates every policy](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-value-ge-policy.md)

## Sources

- A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*, working draft of June 27, 2026, <https://rltheorybook.github.io/rltheorybook_ABJKS.pdf>: Section 1.2, pp. 9–10 (finite-horizon MDPs with time-dependent transitions and rewards in $[0, 1]$, policies that choose "at each time $h$, a distribution over actions conditioned on the observed history up to time $h$", and Theorem 1.9, which defines $Q^\star_h(s, a) = \sup_\pi Q^\pi_h(s, a)$ over all "possibly non-stationary and randomized" policies, characterizes it by the recursion (1.7) with $Q^\star_H \equiv 0$, and shows that a policy taking at each step an action maximizing $Q^\star_h$ is optimal), here with transitions and rewards that do not depend on the step, and Section 1.3.3, p. 15 (the recursion (1.8) computes $Q^\star_h$ by backward induction).
