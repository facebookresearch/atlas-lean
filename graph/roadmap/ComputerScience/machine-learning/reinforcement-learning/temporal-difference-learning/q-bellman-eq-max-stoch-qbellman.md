# The Bellman optimality operator dominates the Bellman operators of policies

Let $M$ be a
Markov decision process with a finite set of states $X$, a finite nonempty set of actions $A$, real
rewards $r(x,a)$ and nonnegative real transition values $P(x' \mid x,a)$, and let $\gamma \ge 0$.
For a Q-function $Q : X \times A \to \mathbb{R}$ let
$(TQ)(x,a) = r(x,a) + \gamma \sum_{x' \in X} P(x' \mid x,a) \max_{a' \in A} Q(x',a')$, and for a
stochastic policy $\pi$ let $T^\pi Q = r + \gamma P^\pi Q$. Then $T^\pi Q \le TQ$ at every pair for
every stochastic policy $\pi$, with equality when every $\pi(\cdot \mid x')$ is supported on the
maximizing actions of $Q(x', \cdot)$, and some stochastic policy $\pi$ has $T^\pi Q = TQ$; in this
sense $TQ = r + \gamma \max_\pi P^\pi Q$, the maximum being taken at every pair and attained.

In Lean, $T$ is `qBellman M γ`, $T^\pi$ is `stochQBellman M γ π`, $\max_{a'} Q(x', a')$ is
`qMax Q x'`, and the inequality between Q-functions holds at every pair. "Supported on the
maximizing actions" reads: `Q (x', a') = qMax Q x'` whenever `π.prob x' a' ≠ 0`. The declaration
assumes only that the transition values and $\gamma$ are nonnegative. The source's setting, with a
nonempty set of states, transition probabilities summing to $1$ over $x'$ and $0 \le \gamma < 1$, is
a special case.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, Section 1, equation (2), which writes the Bellman optimality operator as $\mathcal{T} Q := r + \gamma \max_\pi P^\pi Q$.
