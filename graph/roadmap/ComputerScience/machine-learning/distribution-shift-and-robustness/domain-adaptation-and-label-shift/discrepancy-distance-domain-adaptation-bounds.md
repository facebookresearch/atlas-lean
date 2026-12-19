# Discrepancy-distance generalization bounds for domain adaptation

For losses that are symmetric and satisfy the triangle inequality, the target loss of any hypothesis is bounded by its source loss plus the discrepancy distance between domains and the losses of the best in-class hypotheses.

**Theorem (discrepancy-distance domain adaptation bound).** Let $H$ be a hypothesis class, $L$ a loss that is symmetric and satisfies the triangle inequality, and for distributions $D$ on the input space and functions $h, h'$ let $\mathcal{L}_D(h, h') = \mathbb{E}_{x \sim D}[L(h(x), h'(x))]$. The discrepancy distance between distributions $P$ and $Q$ is

$$
\operatorname{disc}_L(P, Q) = \sup_{h, h' \in H} \bigl| \mathcal{L}_P(h, h') - \mathcal{L}_Q(h, h') \bigr| .
$$

Let $P$ be the target and $Q$ the source distribution with labeling functions $f_P, f_Q$, and let $h^*_P, h^*_Q \in H$ minimize $\mathcal{L}_P(\cdot, f_P)$ and $\mathcal{L}_Q(\cdot, f_Q)$ respectively. Then for every $h \in H$,

$$
\mathcal{L}_P(h, f_P) \le \mathcal{L}_P(h^*_P, f_P) + \mathcal{L}_Q(h, h^*_Q) + \operatorname{disc}_L(P, Q) + \min\bigl\{ \mathcal{L}_Q(h^*_Q, h^*_P), \, \mathcal{L}_P(h^*_Q, h^*_P) \bigr\}.
$$

Moreover, for bounded losses the discrepancy is estimated from finite samples: with probability at least $1 - \delta$, $\operatorname{disc}_L(P, Q) \le \operatorname{disc}_L(\widehat P, \widehat Q)$ plus Rademacher-complexity terms of the class $\{ x \mapsto L(h(x), h'(x)) \}$ on each sample plus $O(\sqrt{\log(1/\delta)/m})$ terms; for the squared loss and kernel ridge regression, the sample reweighting minimizing the empirical discrepancy is computable by semidefinite programming.

## Expansion

The bound follows from two triangle inequalities, $\mathcal{L}_P(h, f_P) \le \mathcal{L}_P(h, h^*_Q) + \mathcal{L}_P(h^*_Q, h^*_P) + \mathcal{L}_P(h^*_P, f_P)$ and $\mathcal{L}_P(h, h^*_Q) \le \mathcal{L}_Q(h, h^*_Q) + \operatorname{disc}_L(P, Q)$, and a symmetric variant for the minimum. The estimation bound is a uniform-convergence argument for the class of loss differences. Pages needed: the discrepancy distance and its relation to the $\mathcal{H}\Delta\mathcal{H}$ divergence for the 0-1 loss, the two triangle-inequality steps, Rademacher bounds for the empirical discrepancy, and the discrepancy-minimization program.

## Depends on

- [H-Delta-H divergence and domain adaptation bound](../h-delta-h-divergence-and-domain-adaptation-bound.md)

## Proof depends on

- [H-Delta-H divergence and domain adaptation bound](../h-delta-h-divergence-and-domain-adaptation-bound.md)

## Sources

- Y. Mansour, M. Mohri and A. Rostamizadeh, *Domain adaptation: learning bounds and algorithms*, Proceedings of the 22nd Annual Conference on Learning Theory (COLT 2009), 2009; numbering of arXiv:0902.3430v3, Theorems 8 and 9 and Corollary 7. <https://arxiv.org/abs/0902.3430v3>
