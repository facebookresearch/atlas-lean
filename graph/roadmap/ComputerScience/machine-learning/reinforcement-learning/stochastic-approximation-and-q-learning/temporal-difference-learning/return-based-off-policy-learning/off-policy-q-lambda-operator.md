# Q(λ) operator with off-policy corrections

For a target policy $\pi$, a behaviour policy $\mu$ and $\lambda \in [0, 1]$, the off-policy $Q^\pi(\lambda)$ operator adds to a Q-function $Q$ the resolvent $(I - \lambda\gamma P^\mu)^{-1}$ of the behaviour's state-action transitions, applied to the temporal difference $\mathcal{T}^\pi Q - Q$ of the target policy.

Let $M$ be a Markov decision process with a finite nonempty set of states $\mathcal{X}$, a finite nonempty set of actions $\mathcal{A}$, transition probabilities $P(x' \mid x, a)$ that are nonnegative and sum to $1$ over $x'$, and rewards $r(x, a) \in [-R_{\max}, R_{\max}]$, and let $0 \le \gamma < 1$. A Q-function is a map $Q : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$. For a stochastic policy $\sigma$, the operator $P^\sigma$ on Q-functions is

$$
(P^\sigma Q)(x, a) = \sum_{x' \in \mathcal{X}} \sum_{a' \in \mathcal{A}} P(x' \mid x, a)\, \sigma(a' \mid x')\, Q(x', a'),
$$

and $\mathcal{T}^\sigma Q = r + \gamma P^\sigma Q$ is the Q-function Bellman operator of $\sigma$. Let $\pi$ (the target policy) and $\mu$ (the behaviour policy) be stochastic policies and $\lambda \in [0, 1]$. The off-policy $Q^\pi(\lambda)$ operator sends a Q-function $Q$ to

$$
\mathcal{R}^{\pi,\mu}_\lambda Q = Q + (I - \lambda\gamma P^\mu)^{-1}\bigl[\mathcal{T}^\pi Q - Q\bigr],
$$

where $I$ is the identity on Q-functions and $(I - \lambda\gamma P^\mu)^{-1}$ is the inverse of $I - \lambda\gamma P^\mu$, which exists because $\lambda\gamma P^\mu$ has nonnegative entries and row sums $\lambda\gamma < 1$, $P^\mu$ being a stochastic matrix ([Neumann series](../../../../../../Economics/general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)).

## Remarks

The source's claims beyond the statement above. Harutyunyan, Bellemare, Stepleton and Munos define $\mathcal{R}^{\pi,\mu}_\lambda$ as the $\lambda$-weighted average of the $n$-step off-policy corrected operators (Section 3, equation (5), p. 4), and they state that it can be written as $\mathcal{R}^{\pi,\mu}_\lambda Q(x, a) = Q(x, a) + \mathbb{E}_\mu\bigl[\sum_{t \ge 0} (\lambda\gamma)^t \delta^\pi_t\bigr]$, where $\delta^\pi_t = r_t + \gamma\mathbb{E}_\pi Q(x_{t+1}, \cdot) - Q(x_t, a_t)$ is the expected temporal-difference error along a trajectory of $\mu$ (Section 4, p. 5). The source states this without proof. Munos, Stepleton, Harutyunyan and Bellemare identify the operators of $Q^\pi(\lambda)$, for policy evaluation, and of $Q^*(\lambda)$, for control, with the return-based operator for the constant trace $c_s = \lambda$ (Section 2, p. 3; see [Return-based off-policy operator](return-based-off-policy-operator.md)). The source states this without proof.

## Depends on

- [Q-function Bellman operator of a stochastic policy](q-function-bellman-operator.md)
- [Two forms of the state–action transition operator of a stochastic policy](../state-action-kernel-mul-vec-apply.md)
- [Stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)
- [Neumann series for the Leontief inverse when row sums are below one](../../../../../../Economics/general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)

## Proof depends on

None.

## Sources

- A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*, Algorithmic Learning Theory (ALT 2016), Lecture Notes in Computer Science 9925, Springer, 2016, pp. 305–320, doi:10.1007/978-3-319-46379-7_21. Numbers from arXiv:1602.04951v2, <https://arxiv.org/abs/1602.04951v2>: Section 2 (the setting, $P^\pi$ and $\mathcal{T}^\pi$, pp. 2–3), Section 3, equations (4) and (5) (p. 4), Section 4 (the rewriting of (5), p. 5) and Section 5, equation (9) (p. 7), which defines $\mathcal{R}^\pi_\lambda$ in the form above.
- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 2, the paragraph on off-policy $Q^\pi(\lambda)$ and $Q^*(\lambda)$ (p. 3).
