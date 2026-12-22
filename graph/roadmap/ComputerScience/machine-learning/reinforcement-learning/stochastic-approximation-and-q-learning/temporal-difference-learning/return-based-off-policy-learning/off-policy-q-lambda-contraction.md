# The off-policy Q(λ) operator contracts around the target's action value

When the behaviour policy is within $\varepsilon$ of the target policy in $\ell_1$ distance at every state and $\varepsilon < (1-\gamma)/(\lambda\gamma)$, the off-policy $Q^\pi(\lambda)$ operator brings every Q-function closer to the target's action value $Q^\pi$ by the factor $\eta = \frac{\gamma}{1-\lambda\gamma}(1 - \lambda + \lambda\varepsilon) < 1$, and its iterates converge to $Q^\pi$ exponentially fast.

Let $M$, $\gamma$, the operators $P^\sigma$ and $\mathcal{T}^\sigma$, the stochastic policies $\pi$ and $\mu$, and $\mathcal{R}^{\pi,\mu}_\lambda$ be as for the [Q(λ) operator with off-policy corrections](off-policy-q-lambda-operator.md), let $Q^\pi$ be the [action value](../../../performance-difference-lemma/stoch-qvalue.md) of $\pi$, and write $\|Q\| = \max_{(x, a) \in \mathcal{X} \times \mathcal{A}} \lvert Q(x, a) \rvert$ for the supremum norm of a Q-function. Let $0 < \gamma < 1$, $0 < \lambda \le 1$ and $\varepsilon \ge 0$ with

$$
\max_{x \in \mathcal{X}} \sum_{a \in \mathcal{A}} \bigl\lvert \pi(a \mid x) - \mu(a \mid x) \bigr\rvert \le \varepsilon \qquad \text{and} \qquad \varepsilon < \frac{1-\gamma}{\lambda\gamma},
$$

and let

$$
\eta = \frac{\gamma}{1-\lambda\gamma}\,(1 - \lambda + \lambda\varepsilon).
$$

Then $\eta < 1$, every Q-function $Q$ satisfies

$$
\bigl\|\mathcal{R}^{\pi,\mu}_\lambda Q - Q^\pi\bigr\| \le \eta\, \bigl\|Q - Q^\pi\bigr\|,
$$

and for every Q-function $Q$ the iterates $Q_k = (\mathcal{R}^{\pi,\mu}_\lambda)^k Q$ converge to $Q^\pi$ exponentially fast: $\|Q_k - Q^\pi\| = O(\eta^k)$ as $k \to \infty$.

## Remarks

The source's claims beyond the statement above. Munos, Stepleton, Harutyunyan and Bellemare measure how far the behaviour is from the target by $\varepsilon = \max_x \|\pi(\cdot \mid x) - \mu(\cdot \mid x)\|_1$ and credit Harutyunyan et al. with two results for the return-based operator with the trace $c_s = \lambda$: it contracts around $Q^\pi$ when $\lambda < \frac{1-\gamma}{\gamma\varepsilon}$, and around $Q^*$, in the worst case, when $\lambda < \frac{1-\gamma}{2\gamma}$ (Section 2, p. 3; see [The Q*(λ) operator contracts around the optimal action value for small λ](q-star-lambda-contraction.md)).

## Depends on

- [Q(λ) operator with off-policy corrections](off-policy-q-lambda-operator.md)
- [Action value of a stochastic policy](../../../performance-difference-lemma/stoch-qvalue.md)
- [Stochastic policy](../../../stochastic-policies-and-discounted-occupancy/stochastic-policy.md)

## Proof depends on

- [The action value is the unique fixed point of the Q-function Bellman operator](q-function-bellman-operator-fixed-point.md)
- [Two forms of the state–action transition operator of a stochastic policy](../state-action-kernel-mul-vec-apply.md)
- [Neumann series for the Leontief inverse when row sums are below one](../../../../../../Economics/general-equilibrium/leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)

## Sources

- A. Harutyunyan, M. G. Bellemare, T. Stepleton and R. Munos, *Q(λ) with Off-Policy Corrections*, Algorithmic Learning Theory (ALT 2016), Lecture Notes in Computer Science 9925, Springer, 2016, pp. 305–320, doi:10.1007/978-3-319-46379-7_21. Numbers from arXiv:1602.04951v2, <https://arxiv.org/abs/1602.04951v2>: Section 5.1, Lemma 1 (p. 7) and its proof (pp. 7–8), whose last display, on p. 8, is the one-step inequality above. The lemma is stated there for $\varepsilon < \frac{1-\gamma}{\lambda\gamma}$, a condition that needs $\lambda\gamma > 0$, hence the hypotheses $\gamma > 0$ and $\lambda > 0$ here.
- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 2, the paragraph on off-policy $Q^\pi(\lambda)$ and $Q^*(\lambda)$ (p. 3).
