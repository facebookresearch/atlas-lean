# Pareto-weighted disclosure reduces to profit maximization with shifted profits

In [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md), fix a weight $\lambda \in [0, 1]$ on the Receiver and let the designer maximize $W_\lambda(\sigma) = \lambda U_R(\sigma) + (1 - \lambda) U_S(\sigma)$. Then:

1. $W_\lambda(\sigma)$ equals the Sender's payoff $U_S$ in the same model with each profit $\pi_i$ replaced by $\hat\pi_i(\lambda) = \tfrac{\lambda}{2} v_i + (1 - \lambda)\pi_i$, for every disclosure rule $\sigma$; so the two problems have the same maximizers.
2. Suppose the values $v_i$ are pairwise distinct. Then there is $\bar\lambda < 1$ such that for every $\lambda \in (\bar\lambda, 1]$ every maximizer of $W_\lambda$ reveals the prospect: each signal sent with positive probability has a pool of one prospect.

## Proof sketch

For each signal,

$$
\lambda \tfrac12 \mathbb{E}[v \mid s]^2 + (1 - \lambda)\mathbb{E}[\pi \mid s]\mathbb{E}[v \mid s] = \mathbb{E}[\hat\pi(\lambda) \mid s]\, \mathbb{E}[v \mid s]
$$

by linearity of the posterior mean, which gives part 1. For part 2, the shifted payoffs of prospects $i \ne j$ satisfy

$$
(\hat\pi_i - \hat\pi_j)(v_i - v_j) = \tfrac{\lambda}{2}(v_i - v_j)^2 + (1 - \lambda)(\pi_i - \pi_j)(v_i - v_j).
$$

This is positive for $\lambda = 1$, and for $\lambda < 1$ it is positive whenever $(\pi_i - \pi_j)(v_i - v_j) \ge 0$ or

$$
\lambda > \hat\lambda_{ij} = \big(1 + \tfrac12 |v_i - v_j| / |\pi_i - \pi_j|\big)^{-1} < 1.
$$

With $\bar\lambda$ the largest $\hat\lambda_{ij}$ over pairs with $(\pi_i - \pi_j)(v_i - v_j) < 0$ (and $\bar\lambda = 0$ if there are none), every two shifted prospects are strictly ordered for $\lambda > \bar\lambda$, so by [the collinearity of pooled prospects](pooled-prospects-lie-on-a-line-without-strict-order.md) every pool of a maximizer has one prospect.

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)

## Proof depends on

- [Prospects pooled by a profit-maximizing rule lie on a line and are not strictly ordered](pooled-prospects-lie-on-a-line-without-strict-order.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section VIII.A, the objective (16), the shifted profits $\hat\pi(\lambda)$, the products $Z_{ij}(\lambda)$ and the threshold $\hat\lambda_{ij}$. This page states the conclusion for pairwise distinct values, as every maximizer revealing the prospect. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
