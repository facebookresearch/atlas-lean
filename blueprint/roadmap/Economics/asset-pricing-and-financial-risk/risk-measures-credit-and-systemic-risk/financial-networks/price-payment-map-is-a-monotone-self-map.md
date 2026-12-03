# Price-payment map is a monotone self-map

Consider the setting of [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md), with $\sum_j C_{ij} < 1$ and $\lambda_i > 0$ for every bank $i$, and with $w^*(p, q)$ the unique essential net worths vector of [essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md). Let $\mathcal{D} = [0, \bar p] \times [q_{\min}, q_0]$, ordered componentwise, and $\Phi(p, q) = \big( \chi(p, q), f(\theta(p, q)) \big)$ for $(p, q) \in \mathcal{D}$, so that the price-payment equilibria are the fixed points of $\Phi$ in $\mathcal{D}$.

**Theorem.**

1. $\Phi$ maps $\mathcal{D}$ into itself.
2. $\Phi$ is monotone: if $(p^1, q^1) \le (p^2, q^2)$ in $\mathcal{D}$, then $\Phi(p^1, q^1) \le \Phi(p^2, q^2)$.

*Proof.* Note $q \ge q_{\min} > 0$ on $\mathcal{D}$, since $f$ is positive. With $d_i(p, q)$, $X_i$ and $g_i$ as in the proof of the essential net worths theorem, $\mu_i(p, q) \sum_j C_{ji} \max(w^*_j(p, q), 0)$ $= g_i\big( X_i(w^*(p, q)) \big) \ge 0$. So $\eta_i \ge 0$, and $\eta_i$ is non-decreasing on $\mathcal{D}$: $\sum_j \Pi_{ji} p_j$ is; $X_i(w^*(p, q))$ is, by part 2 of that theorem and $C \ge 0$; and $g_i$ is non-decreasing in $x$ and non-increasing in $d_i$, which is non-increasing in $(p, q)$.

1. If $r_i + s_i q + \eta_i(p, q) \ge \bar p_i$, then $\chi_i(p, q) = \bar p_i$. Otherwise $0 \le \alpha (r_i + s_i q) + \beta \eta_i(p, q)$ $\le r_i + s_i q + \eta_i(p, q) < \bar p_i$, since $\alpha, \beta \in [0, 1]$ and $r_i, s_i, q, \eta_i \ge 0$. Each term of $\theta$ lies in $[0, s_i]$, so $\theta(p, q) \in [0, \sum_i s_i]$, and since $f$ is decreasing, $f(\theta(p, q)) \in [f(\sum_i s_i), f(0)] = [q_{\min}, q_0]$.
2. In each term of $\theta$, the numerator

    $$
    \max\big( \bar p_i - r_i - \sum_j \Pi_{ji} p_j - I_i \lambda_i X_i(w^*(p, q)), 0 \big)
    $$

    is non-negative and non-increasing, and the denominator $q > 0$ is non-decreasing. So $\theta$ is non-increasing on $\mathcal{D}$, and $f(\theta(p^1, q^1)) \le f(\theta(p^2, q^2))$. For $\chi_i$, put $A^k = r_i + s_i q^k + \eta_i(p^k, q^k)$, so $A^1 \le A^2$.

   - If $A^2 < \bar p_i$, then $A^1 < \bar p_i$ and $\chi_i(p^k, q^k) = \alpha (r_i + s_i q^k) + \beta \eta_i(p^k, q^k)$, which is non-decreasing in $k$.
   - If $A^1 \ge \bar p_i$, both values equal $\bar p_i$.
   - If $A^1 < \bar p_i \le A^2$, then $\chi_i(p^2, q^2) = \bar p_i > A^1$ $\ge \alpha (r_i + s_i q^1) + \beta \eta_i(p^1, q^1)$ $= \chi_i(p^1, q^1)$. $\square$

## Depends on

- [Price-payment equilibrium with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): $\chi$, $\eta$, $\theta$, $f$ and price-payment equilibria.
- [Essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md): the essential net worths vector and its monotonicity.

## Proof depends on

- Essential net worths exist, are unique and are monotone, linked under Depends on: part 2 and the function $g_i$ from its proof.
- The remaining steps are checked on the page.

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: Lemma 3.1 and its proof in the section “Proofs” (for $\lambda \in [0, 1]^n$; this page assumes $\lambda_i > 0$, since the formula for $\nu_i$ does not define it when $\lambda_i = 0$).
