# Soft-max policies with non-decreasing parameters are increasingly greedy when Q changes by action-independent amounts

If $(\beta_k)$ is a non-decreasing sequence of soft-max parameters and, at every state, $Q_{k+1} - Q_k$ is the same for every action, then the soft-max policies of the $Q_k$ with parameters $\beta_k$ are increasingly greedy with respect to $(Q_k)$.

Let $M$ be a Markov decision process with a finite nonempty set of states $X$, a finite nonempty set of actions $A$ and transition probabilities $P(x' \mid x,a)$ that are nonnegative and sum to $1$ over $x'$. For a Q-function $Q : X \times A \to \mathbb{R}$ and a real number $\beta$, the soft-max policy of $Q$ with parameter $\beta$ is

$$\pi(b \mid y) = \frac{e^{\beta Q(y,b)}}{\sum_{b' \in A} e^{\beta Q(y,b')}} .$$

Let $(\beta_k)_{k \ge 0}$ be a non-decreasing sequence of real numbers and $(Q_k)_{k \ge 0}$ Q-functions $X \times A \to \mathbb{R}$ such that, for every $k \ge 0$ and every state $y$, the difference $Q_{k+1}(y,b) - Q_k(y,b)$ is the same for every action $b \in A$. Let $\pi_k$ be the soft-max policy of $Q_k$ with parameter $\beta_k$ for each $k$. Then $(\pi_k)$ is [increasingly greedy](increasingly-greedy-policies.md) with respect to $(Q_k)$: $P^{\pi_{k+1}}Q_{k+1} \ge P^{\pi_k}Q_{k+1}$ for every $k$.

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Stochastic Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/stochastic.md)
- [Sum over a finite set](../../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Softmax policy](../../../natural-policy-gradient/softmax.md)
- [Increasingly greedy sequence of policies](increasingly-greedy-policies.md)
- [Q-function Bellman operator of a stochastic policy](../q-function-bellman-operator.md)

## Proof depends on

- [Increasingly greedy sequence of policies](increasingly-greedy-policies.md)
- [Q-function Bellman operator of a stochastic policy](../q-function-bellman-operator.md)
- [Two forms of the state–action transition operator of a stochastic policy](../../state-action-kernel-mul-vec-apply.md)
- [Derivative of a softmax mean along a line of scores](../../../../../../Analysis/special-functions/elementary-transcendental-functions/log-sum-exp-softmax-and-softplus/has-deriv-at-dot-product-softmax.md)

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan, M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 1 (p. 2, the setting); Appendix B, Lemma 3 (p. 10) and its proof (p. 11).
