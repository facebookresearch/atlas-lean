# History-dependent randomized policies and trajectory laws

Let a finite [MDP](../../value-iteration/mdp.md) have states $S$, actions $A$ with sets $A(s)$ of available
actions and transition probabilities $P$. A history of length $t$ is $h_t = (s_0, a_0, \dots, s_t)$ with
$a_j \in A(s_j)$. A history-dependent randomized policy assigns to every history $h_t$ a probability distribution
$\pi(\cdot \mid h_t)$ on $A(s_t)$. Together with an initial state $s_0$ it determines, for each $t$, a probability
mass function on histories of length $t$, by the finite product of the policy and transition kernels: a history
$h_t$ that starts at $s_0$ has mass $\prod_{j=0}^{t-1} \pi(a_j \mid h_j) \, P(s_{j+1} \mid s_j, a_j)$, where
$h_j = (s_0, a_0, \dots, s_j)$, and a history that starts at another state has mass $0$.

## Remarks

- *The source.* For an MDP $M = (\mathcal S, \mathcal A, P, r, \gamma, \mu)$ the source has "A transition function
  $P : \mathcal S \times \mathcal A \to \Delta(\mathcal S)$" (Section 1.1, p. 3). It writes the history as
  "$\tau_t := (s_0, a_0, r_0, s_1, \dots, a_{t-1}, r_{t-1}, s_t)$" and states: "a policy is a (possibly randomized)
  mapping $\pi : \mathcal H \to \Delta(\mathcal A)$, where $\mathcal H$ is the set of all finite trajectories of the
  form above (i.e. histories of all lengths that end in a state). At time $t$, the action is sampled as
  $a_t \sim \pi(\cdot \mid \tau_t)$." (Section 1.1.1, p. 4). Its agent "receives the immediate reward
  $r_t = r(s_t, a_t)$" (Section 1.1.1, p. 3). The statement records no rewards in the histories and restricts the
  actions to the sets $A(s)$.
- *Conventions.* The transition probabilities $P(s' \mid s, a)$ are nonnegative and sum to $1$ over $s'$. The
  policy's distributions are given for every sequence $(s_0, a_0, \dots, s_t)$ of states and actions, also when an
  action lies outside the sets $A(s_j)$, and each gives mass $0$ to the actions outside $A(s_t)$. The probability
  mass function is on all such sequences of length $t$; for those with an action outside the sets $A(s_j)$ see
  [Law apply eq zero of not legal](law-apply-eq-zero-of-not-legal.md).

## Related topics

- [Value of a Markov policy](../../optimality-of-stationary-policies/markov-value.md)

## Sources

- A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
  working draft of June 27, 2026, Sections 1.1 and 1.1.1 (pp. 3–4).
  <https://rltheorybook.github.io/rltheorybook_ABJKS.pdf>
