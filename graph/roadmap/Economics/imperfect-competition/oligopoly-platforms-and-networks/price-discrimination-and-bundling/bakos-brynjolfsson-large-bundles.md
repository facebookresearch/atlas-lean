# Bakos-Brynjolfsson bundling of information goods

Bakos and Brynjolfsson show that pure bundling of many zero-marginal-cost goods lets a monopolist extract nearly all surplus: by the law of large numbers, values for a large bundle concentrate, so profit per good approaches the mean value and deadweight loss vanishes.

**Setting.** Take the bundling problem with $m$ goods and zero marginal costs. A consumer's values $v_1,v_2,\dots$ are independent and identically distributed on $[0,\bar v]$ with mean $\mu>0$. Let $\pi_m$ be the maximal profit per good from pure bundling of goods $1,\dots,m$, and $\mathrm{DWL}_m$ the deadweight loss per good at the optimal bundle price.

**Theorem (Bakos and Brynjolfsson 1999).**

$$
\lim_{m\to\infty}\pi_m=\mu,\qquad \lim_{m\to\infty}\mathrm{DWL}_m=0,
$$

and consumer surplus per good also tends to $0$.

## Expansion

- The per-good bundle value $\bar v_m=\frac1m\sum_{k\le m}v_k$ has mean $\mu$ and variance at most $\bar v^2/m$.
- For large $m$ price the bundle at $m(\mu-\varepsilon_m)$ with $\varepsilon_m=m^{-1/3}$; Chebyshev's inequality bounds the nonbuying probability by $\bar v^2m^{-1/3}$.
- Per-good profit is at least $(\mu-\varepsilon_m)(1-\bar v^2m^{-1/3})\to\mu$, and it is at most $\mu$ because total surplus per good is $\mu$.
- Deadweight loss and consumer surplus per good are bounded by $\mu-\pi_m\to 0$.

## Depends on

- [Multiproduct monopoly bundling problem](mixed-bundling-problem.md)

## Proof depends on

- [Multiproduct monopoly bundling problem](mixed-bundling-problem.md)

## Sources

- [Bakos and Brynjolfsson (1999), Bundling Information Goods: Pricing, Profits, and Efficiency, Management Science 45](https://doi.org/10.1287/mnsc.45.12.1613)
