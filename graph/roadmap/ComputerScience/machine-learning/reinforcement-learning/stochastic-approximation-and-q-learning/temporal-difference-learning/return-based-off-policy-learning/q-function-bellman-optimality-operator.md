# Q-function Bellman optimality operator

The Bellman optimality operator on Q-functions is defined by replacing the policy average of the next action with a maximum: $(TQ)(x,a) = r(x,a) + \gamma \sum_{x'} P(x' \mid x,a) \max_{a'} Q(x',a')$.

Let $K$ be a field carrying a linear order, let $M$ be a [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md) with a finite set of states $X$, a finite nonempty set of actions $A$, rewards $r(x,a) \in K$ and transition values $P(x' \mid x,a) \in K$, which need not be nonnegative or sum to $1$ over $x'$, and let $\gamma \in K$. For a Q-function $Q : X \times A \to K$ define

$$(TQ)(x,a) = r(x,a) + \gamma \sum_{x' \in X} P(x' \mid x,a) \max_{a' \in A} Q(x',a') .$$

The maximum exists because $A$ is finite and nonempty. The source's setting is the special case in which $K = \mathbb{R}$, the set $X$ is nonempty, the transition values are probabilities, [nonnegative with sum $1$ over $x'$](../../../../../heuristic-search-and-planning/value-iteration/stochastic.md), and $0 \le \gamma < 1$.

## Remarks

The source's claims beyond the statement above. Munos, Stepleton, Harutyunyan and Bellemare write the operator as $\mathcal{T}Q := r + \gamma \max_\pi P^\pi Q$ (Section 1, equation (2)), with a maximum over policies in place of the maximum over actions. [The Bellman optimality operator dominates the Bellman operators of policies](../q-bellman-eq-max-stoch-qbellman.md) compares $T$ with the [Bellman operators $T^\pi$ of stochastic policies](q-function-bellman-operator.md) and says in which sense the two forms agree.

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 1, equation (2).
