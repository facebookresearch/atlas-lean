# Q-function Bellman operator of a stochastic policy

Let $M$ be a [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md) with finitely
many states $S$ and actions $A$, real rewards $r(x, a)$ and real transition values $P(x' \mid x, a)$, which need not be
nonnegative or sum to $1$, let $\gamma$ be a real number and let $\pi$ be a
[stochastic policy](../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md). The operator sends a
Q-function $Q : S \times A \to \mathbb{R}$ to the Q-function $T^\pi Q = r + \gamma P^\pi Q$. Here the reward is the
Q-function $(x, a) \mapsto r(x, a)$, and $P^\pi Q$ is the product of the
[matrix](../../../../not-yet-classified/simulation-lemma-q/state-action-kernel.md) $P^\pi$ on state–action pairs with
entries $P^\pi((x, a), (x', a')) = P(x' \mid x, a)\, \pi(a' \mid x')$ and the vector $Q$:
$(P^\pi Q)(x, a) = \sum_{x' \in S} \sum_{a' \in A} P(x' \mid x, a)\, \pi(a' \mid x')\, Q(x', a')$.

## Remarks

**The source's claims beyond the statement above.** Munos, Stepleton, Harutyunyan and Bellemare (Section 1, p. 2).

Munos et al., Section 2, p. 3.

Munos et al., Section 1, p. 2.

Munos et al., Theorem 2, p. 5.

## Related topics

- [Bellman operator of a policy](../../../../heuristic-search-and-planning/value-iteration/policy-bellman.md)

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*,
  Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2,
  <https://arxiv.org/abs/1606.02647v2>: Section 1 (p. 2, the setting, the definitions of $P^\pi$ and of the Bellman
  operator $\mathcal{T}^\pi$, and the supremum norm), Section 2 (p. 3, the notation $\mathbb{E}_\pi Q$), Theorem 2
  (p. 5, the vector $e$) (not read; unverified).
