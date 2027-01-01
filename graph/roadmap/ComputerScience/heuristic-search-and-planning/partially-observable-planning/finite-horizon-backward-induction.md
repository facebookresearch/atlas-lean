# Finite-horizon backward induction

Let a finite [Markov decision process](../value-iteration/mdp.md) have states $S$, a finite nonempty set $A$ of actions, every action available in every state, [stochastic](../value-iteration/stochastic.md) transition probabilities $P(s' \mid s, a)$ (nonnegative and summing to $1$ over $s'$) and real rewards $r(s, a)$, and fix a horizon $H \ge 1$. Define, indexing by the time $h$ (with $H - h$ steps to go), $Q_H(s, a) = 0$ and, for $h = H - 1, \dots, 0$,

$$Q_h(s, a) = r(s, a) + \sum_{s' \in S} P(s' \mid s, a) \max_{a' \in A} Q_{h+1}(s', a'),$$

so that $\max_{a \in A} Q_h(s, a)$ is the $(H - h)$-step [finite-horizon value](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-value.md) of $s$ with discount $\gamma = 1$.

Let $\pi^\star$ be a deterministic Markov policy that at time $h$ in state $s$ takes an action maximizing $Q_h(s, \cdot)$, with ties broken arbitrarily; for instance the [backward-recursion greedy policy](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-greedy.md) with $H - h$ steps to go. Read $\pi^\star$ as the [history-dependent randomized policy](../markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md) that puts mass $1$ on that action after any history of length $h$ ending in $s$.

Then, for every initial state $s$, the supremum of the expected total reward $\mathbb{E}\bigl[\sum_{t=0}^{H-1} r(s_t, a_t)\bigr]$, the expectation taken under the trajectory law from $s_0 = s$, over all history-dependent randomized policies equals $\max_{a \in A} Q_0(s, a)$, and $\pi^\star$ attains it.

So over a finite horizon neither history nor randomization helps: an optimal policy is computed backwards from the horizon, one step at a time.

## Depends on

- [Markov decision process](../value-iteration/mdp.md)
- [Stochastic Markov decision process](../value-iteration/stochastic.md)
- [Finite-horizon value](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-value.md)
- [Finite Horizon Greedy](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-greedy.md)
- [History-dependent randomized policies and trajectory laws](../markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

- [Backward recursion attains the finite-horizon value](../markov-decision-processes/finite-horizon-bellman-problems/finite-horizon-greedy-value.md)
- [Truncated-horizon bound for history-dependent policies](../markov-decision-processes/sum-range-discounted-reward-add-le-value.md)

## Sources

- L. Kallenberg, *Markov Decision Processes*, lecture notes, University of Leiden, version of September 5, 2013 (the date of the PDF), <https://www.math.leidenuniv.nl/~spieksmafm//colleges/LNMB-MDP/Lecture-notes-Kallenberg.pdf>: Section 1.2, (1.1) and (1.2), describes histories and the decision rules they support; (1.8) gives the finite-horizon expected reward. The value is the supremum of this reward over policies. For the time-independent rewards and transitions here, the [truncated-horizon bound](../markov-decision-processes/sum-range-discounted-reward-add-le-value.md) with $\gamma=1$ and $W=0$ bounds the expected total of every history-dependent randomized policy by $\max_a Q_0(s,a)$. Attainment follows from Section 2.2, Theorem 2.1 and its proof (p. 30): starting with zero terminal value and taking a maximizing action at each backward step gives a deterministic optimal policy. We number stages from zero.
- A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*, working draft of June 27, 2026 (an unrefereed working draft, cited beside the notes above), <https://rltheorybook.github.io/rltheorybook_ABJKS.pdf>: Section 1.2, pp. 9–10, treats randomized decisions based on the observed history, with time-dependent transitions and rewards in $[0,1]$. Theorem 1.9 identifies the optimal action values by (1.7) with zero terminal values and proves optimality of maximizing actions. Section 1.3.3, p. 15, gives the backward computation in (1.8). Here rewards are real and neither rewards nor transitions depend on the stage.
