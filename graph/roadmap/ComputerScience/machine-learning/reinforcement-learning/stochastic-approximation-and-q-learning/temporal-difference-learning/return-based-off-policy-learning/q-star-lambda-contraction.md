# The Q*(λ) operator contracts around the optimal action value for small λ

For a fixed behaviour policy $\mu$, the operator $\mathcal{R}^*_\lambda Q = Q + (I - \lambda\gamma P^\mu)^{-1}[\mathcal{T} Q - Q]$ of $Q^*(\lambda)$ brings every Q-function closer to the optimal action value $Q^*$ by the factor $\frac{\gamma + \lambda\gamma}{1 - \lambda\gamma}$, which is less than $1$ when $\lambda < \frac{1-\gamma}{2\gamma}$; its iterates then converge to $Q^*$ exponentially fast.

Let $M$, $\gamma$, the operator $P^\mu$ of a stochastic behaviour policy $\mu$ and $\lambda \in [0, 1]$ be as for the [Q(λ) operator with off-policy corrections](off-policy-q-lambda-operator.md), and write $\|Q\| = \max_{(x, a) \in \mathcal{X} \times \mathcal{A}} \lvert Q(x, a) \rvert$ for the supremum norm of a Q-function. Let $\mathcal{T}$ be the [Q-function Bellman optimality operator](q-function-bellman-optimality-operator.md),

$$
(\mathcal{T} Q)(x, a) = r(x, a) + \gamma \sum_{x' \in \mathcal{X}} P(x' \mid x, a) \max_{a' \in \mathcal{A}} Q(x', a'),
$$

and $Q^*$ the [optimal action value](optimal-action-value-fixed-point.md), the unique Q-function with $\mathcal{T} Q^* = Q^*$. For a Q-function $Q$ let

$$
\mathcal{R}^*_\lambda Q = Q + (I - \lambda\gamma P^\mu)^{-1}\bigl[\mathcal{T} Q - Q\bigr].
$$

Then every Q-function $Q$ satisfies

$$
\bigl\|\mathcal{R}^*_\lambda Q - Q^*\bigr\| \le \frac{\gamma + \lambda\gamma}{1 - \lambda\gamma}\, \bigl\|Q - Q^*\bigr\|,
$$

and if $\gamma > 0$ and $\lambda < \frac{1-\gamma}{2\gamma}$, then for every Q-function $Q$ the iterates $Q_k = (\mathcal{R}^*_\lambda)^k Q$ converge to $Q^*$ exponentially fast.

## Depends on

- [Q(λ) operator with off-policy corrections](off-policy-q-lambda-operator.md)
- [Q-function Bellman optimality operator](q-function-bellman-optimality-operator.md)
- [The optimal action value is the unique fixed point of the Q-function optimality operator](optimal-action-value-fixed-point.md)
- [Stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)

## Proof depends on

- [The optimal action value is the unique fixed point of the Q-function optimality operator](optimal-action-value-fixed-point.md)
- [Action values are $\gamma$-Lipschitz in the value estimate](../../../../../heuristic-search-and-planning/value-iteration/abs-q-value-sub-le.md)
- [Two forms of the state–action transition operator of a stochastic policy](../state-action-kernel-mul-vec-apply.md)
- [Neumann series for the Leontief inverse when row sums are below one](../../../../../../Economics/general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)

## Sources

- A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*, Algorithmic Learning Theory (ALT 2016), Lecture Notes in Computer Science 9925, Springer, 2016, pp. 305–320, doi:10.1007/978-3-319-46379-7_21. Numbers from arXiv:1602.04951v2, <https://arxiv.org/abs/1602.04951v2>: Section 2 ($\mathcal{T} Q = r + \gamma \max_\pi P^\pi Q$ and $Q^*$ as its unique fixed point, p. 3), Section 5, equation (10) (p. 7), and Section 5.2, Lemma 2 and its proof (p. 8), whose threshold $\frac{1-\gamma}{2\gamma}$ needs $\gamma > 0$.
- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 2, the paragraph on off-policy $Q^\pi(\lambda)$ and $Q^*(\lambda)$ (p. 3).
