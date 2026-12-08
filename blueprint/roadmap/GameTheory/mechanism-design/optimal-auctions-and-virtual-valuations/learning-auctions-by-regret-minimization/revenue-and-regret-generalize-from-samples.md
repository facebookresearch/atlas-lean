# Revenue and regret generalize from samples

In [regret-constrained auction learning](auction-design-as-regret-constrained-learning.md), assume $v_i(S) \le 1$ for all bidders and bundles, let $\mathcal M$ be a class of individually rational auctions and fix $\delta \in (0, 1)$. With probability at least $1 - \delta$ over a sample of $L$ profiles from $F$, every $(g^w, p^w) \in \mathcal M$ satisfies

$$
\mathbb E_{v \sim F}\Big[ -\sum_{i} p_i^w(v) \Big] \le -\frac{1}{L} \sum_{\ell = 1}^{L} \sum_{i = 1}^{n} p_i^w(v^{(\ell)}) + 2n\Delta_L + Cn\sqrt{\frac{\log(1/\delta)}{L}}
$$

and

$$
\frac{1}{n} \sum_{i=1}^n \mathrm{rgt}_i(w) \le \frac{1}{n} \sum_{i=1}^n \widehat{\mathrm{rgt}}_i(w) + 2\Delta_L + C'\sqrt{\frac{\log(1/\delta)}{L}},
$$

where

$$
\Delta_L = \inf_{\epsilon > 0} \Big\{ \frac{\epsilon}{n} + 2\sqrt{\frac{2 \log \mathcal N_\infty(\mathcal M, \epsilon / 2)}{L}} \Big\}
$$

and $C, C'$ are distribution-independent constants.

## Proof sketch

A uniform convergence bound over the class: cover $\mathcal M$ by $\mathcal N_\infty(\mathcal M, \epsilon/2)$ balls in the $\ell_{\infty,1}$ distance, under which revenue and regret change by at most a multiple of $\epsilon$, and apply a concentration inequality with a union bound over the cover; individual rationality and bounded values keep payments in $[0, 1]$ per bidder.

## Depends on

- [Auction design as regret-constrained learning](auction-design-as-regret-constrained-learning.md)

## Proof depends on

None.

## Sources

- Paul Dütting, Zhe Feng, Harikrishna Narasimhan, David C. Parkes and Sai Srivatsa Ravindranath, "Optimal Auctions through Deep Learning", Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 1706–1715, Section 2, Theorem 1 (pp. 1708–1709); proof in the paper's appendix.
