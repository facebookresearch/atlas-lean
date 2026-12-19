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

- L. Kallenberg, *Markov Decision Processes*, lecture notes, University of Leiden, version of September 5, 2013 (the date of the PDF), <https://www.math.leidenuniv.nl/~spieksmafm//colleges/LNMB-MDP/Lecture-notes-Kallenberg.pdf>: Section 1.2 (histories $H_t$ (1.1), decision rules on histories (1.2), "Let $C$ denote the set of all policies", the total expected reward $v_i^T(R)$ (1.8) and the value vector $v^T = \sup_{R \in C} v^T(R)$) and Section 2.2, Theorem 2.1 with its proof ("Let $x_i^{T+1} = 0$, $i \in S$. Let for $t = T, T-1, \dots, 1$ consecutively, respectivelely [sic] a deterministic decision rule $f^t$ and a vector $x^t$ be defined as $\{r(f^t) + P(f^t)x^{t+1}\}_i = \max_{a \in A(i)} \{r_i^t(a) + \sum_j p_{ij}^t(a) x_j^{t+1}\}$, $i \in S$ (2.1) and $x^t = r(f^t) + P(f^t)x^{t+1}$. Then, $R^* = (f^1, f^2, \dots, f^T)$ is an optimal policy and $x^1$ is the value vector $v^T$."), here with rewards and transitions that do not depend on the time point and with $Q_h$ indexed from $0$ (only the typesetting of the quotation is changed). The bound $\max_{a \in A} Q_0(s, a)$ on the expected total reward of every history-dependent randomized policy is also the case $\gamma = 1$, $W = 0$ of the [truncated-horizon bound](../markov-decision-processes/sum-range-discounted-reward-add-le-value.md), the only case used; that $\pi^\star$ attains it rests on Theorem 2.1 alone (p. 30, with its proof).
- A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*, working draft of June 27, 2026 (an unrefereed working draft, cited beside the notes above), <https://rltheorybook.github.io/rltheorybook_ABJKS.pdf>: Section 1.2, pp. 9–10 (finite-horizon MDPs with time-dependent transitions and rewards, there in $[0, 1]$, policies that choose "at each time $h$, a distribution over actions conditioned on the observed history up to time $h$", and Theorem 1.9, which defines $Q^\star_h(s, a) = \sup_\pi Q^\pi_h(s, a)$ over all "possibly non-stationary and randomized" policies, characterizes it by the recursion (1.7) with $Q^\star_H \equiv 0$, and shows that a policy taking at each step an action maximizing $Q^\star_h$ is optimal), here with transitions and rewards that do not depend on the step, and Section 1.3.3, p. 15 (the recursion (1.8) computes $Q^\star_h$ by backward induction).
