# Optimal mark-up under nested-logit demand for quality

In the [Fajgelbaum–Grossman–Helpman model](nested-logit-quality-model.md), consider a firm producing variety $j \in J_q$ with unit labor cost $c_q$ and fixed cost $f_q$. As in the model, the firm takes the aggregate sums in the nested-logit shares $\rho_{j|q}$ and $\rho_q(y)$ as given. Then, writing $S_q = \sum_{l \in J_q}e^{-p_lq/\theta_q}$ for the given sum, its demand at its own price $p$ is

$$d_j(p) = N\,\mathbb E\Bigl[\frac{e^{-pq/\theta_q}}{S_q}\,\rho_q(y)\Bigr] = A\,e^{-pq/\theta_q}, \qquad A = \frac{N\,\mathbb E[\rho_q(y)]}{S_q} > 0,$$

with $\rho_q(y)$ held at its given value, and its profit is $\pi(p) = (p - c_q)\,d_j(p) - f_q$.

**Theorem.**

1. $\pi$ has a unique maximizer on $\mathbb R$, the price $p_q = c_q + \theta_q/q$; so the absolute mark-up $\theta_q/q$ is common to all varieties of quality $q$.
2. For two qualities $L < H$, the mark-up on quality $H$ exceeds that on quality $L$ if and only if $\theta_H/H > \theta_L/L$.


## Depends on

- [Fajgelbaum–Grossman–Helpman model of income distribution and product quality](nested-logit-quality-model.md)

## Proof depends on

No page.

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section II.B, pp. 730–731: the profit $\pi_j = d_j(p_j - c_q) - f_q$, the assumption that the firm ignores the dependence of the sums in (3) and (4) on its own price, the pricing rule (6) $p_q = c_q + \theta_q/q$, and the remark that "the markup on high-quality goods will be greater than that on low-quality goods if and only if $\theta_q/q$ is increasing in $q$". The maximization argument above is this page's; the published text states (6). Read in the published version.
