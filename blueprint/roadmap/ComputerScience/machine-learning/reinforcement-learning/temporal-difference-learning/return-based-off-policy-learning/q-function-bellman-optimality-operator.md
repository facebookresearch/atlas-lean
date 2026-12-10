# Q-function Bellman optimality operator

Let $M$ be a Markov decision process with a finite set of states $S$, a finite nonempty set of actions $A$, and rewards $r(s, a)$ and transition values $p(s, a, s')$ in a linearly ordered field $K$, and let $\gamma \in K$. The Q-form Bellman optimality operator $T$ sends an action-value estimate $Q : S \times A \to K$ to

$$(TQ)(s, a) = r(s, a) + \gamma \sum_{s' \in S} p(s, a, s') \max_{b \in A} Q(s', b);$$

the maximum exists because $A$ is finite and nonempty.

## Remarks

The source's claims beyond the statement above. Munos, Stepleton, Harutyunyan and Bellemare, Section 1 (p. 2): "$\mathcal X$ is a finite state space, $\mathcal A$ the action space, $\gamma \in [0, 1)$ the discount factor, $P$ the transition function mapping state-action pairs $(x, a) \in \mathcal X \times \mathcal A$ to distributions over $\mathcal X$, and $r : \mathcal X \times \mathcal A \to [-R_{\mathrm{MAX}}, R_{\mathrm{MAX}}]$ is the reward function. For notational simplicity we will consider a finite action space" and "The Bellman optimality operator introduces a maximization over the set of policies: $\mathcal T Q := r + \gamma \max_\pi P^\pi Q$. (2)"; that form, with the maximum taken at every pair, is on [The Bellman optimality operator dominates the Bellman operators of policies](../q-bellman-eq-max-stoch-qbellman.md). It goes on: "Its fixed point is $Q^*$, the unique optimal value function (Puterman, 1994)." The source states this without proof, citing Puterman (1994).

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 1, equation (2) (p. 2).
