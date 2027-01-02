# Armstrong cost-based tariffs for many-product firms

Armstrong shows that a firm selling many products to consumers whose tastes are independent across products can extract almost all available surplus with a simple cost-based two-part tariff: unit prices at marginal cost plus one fixed fee.

**Setting.** A firm sells products $k=1,\dots,m$ with constant marginal costs $c_k$. A consumer's utility is additive across products, $\sum_ku_k(q_k,\theta_k)-T$ for tariff payment $T$, with per-product surpluses at marginal-cost prices $s_k(\theta_k)\in[0,\bar s]$ for a common bound $\bar s$. Taste parameters $\theta_1,\dots,\theta_m$ are independent across products, and mean surpluses $\mu_k=\mathbb E\,s_k(\theta_k)$ satisfy $\mu_k\ge\underline\mu>0$. Let $\Pi_m^{\max}=\sum_k\mu_k$ be the full-surplus benchmark and $\Pi_m^{CB}$ the profit from the best tariff charging $c_k$ per unit plus a fixed fee.

**Theorem (Armstrong 1999).** 

$$
\lim_{m\to\infty}\frac{\Pi_m^{CB}}{\Pi_m^{\max}}=1 .
$$

Since optimal nonlinear pricing earns at most $\Pi_m^{\max}$, the cost-based two-part tariff captures a fraction of maximal profit tending to one.

## Expansion

- At marginal-cost unit prices, a consumer's total surplus is $S_m=\sum_ks_k(\theta_k)$, independent of the fee.
- By independence and boundedness, $S_m/\Pi_m^{\max}\to 1$ in probability, with a Chebyshev bound of order $\bar s/(\underline\mu\sqrt m)$ on deviations.
- Charging the fee $(1-\varepsilon_m)\Pi_m^{\max}$ with $\varepsilon_m\to 0$ slowly keeps the participation probability tending to one.
- Profit per unit of benchmark therefore tends to one.

## Depends on

- [Multiproduct monopoly bundling problem](mixed-bundling-problem.md)

## Proof depends on

- [Multiproduct monopoly bundling problem](mixed-bundling-problem.md)

## Sources

- [Armstrong (1999), Price Discrimination by a Many-Product Firm, Review of Economic Studies 66](https://doi.org/10.1111/1467-937x.00082)
