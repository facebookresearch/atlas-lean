# Subsidy constraints and the terms of trade in the Horn–Maggi–Staiger model

In the [Horn–Maggi–Staiger model](horn-maggi-staiger-model.md), Home’s welfare is jointly concave in the tariff and subsidy. Write $d(p; \alpha)$ and $X(q)$ for Home’s demand and supply, $\Gamma(p; \alpha)$ and $\Pi(q)$ for its consumer surplus and profit, and $d^*$, $X^*$, $\Gamma^*$ and $\Pi^*$ for the corresponding Foreign functions of the world price. Fix a state $(\sigma, \gamma, \alpha)$, with production externality $\sigma > 0$, consumption externality $\gamma > 0$ and demand shifter $\alpha$, and suppose that the subsidy is constrained to a value $s$ while Home chooses the tariff $\tau$. Write Home's choice through its import volume $m$: let $p(m; s)$ be the Home consumer price that solves $d(p; \alpha) - X(p + s) = m$, and $P^*(m)$ the world price at which Foreign exports $m$, $E^*(P^*(m)) = m$, where $E^* = X^* - d^*$ is Foreign's export supply, both taken to exist for all $m$ and $s$. Home's welfare is

$$W(m; s) = \Gamma(p; \alpha) + \Pi(p + s) + \bigl(p - P^*(m)\bigr)m - (s - \sigma)X(p + s) - \gamma\,d(p; \alpha), \qquad p = p(m; s),$$

the tariff being $\tau = p(m; s) - P^*(m)$. Suppose that $d(\cdot\,; \alpha)$, $X$ and $E^*$ are twice continuously differentiable with $d' < 0$, $X' > 0$ and $E^{*\prime} > 0$ at all prices; that for each $s$ in a neighborhood of $s^N = \sigma - \gamma$, among the import volumes at which the consumer, producer and world prices are positive, a unique one $\hat M(s)$ maximizes $W(\cdot\,; s)$; and that $W_{mm}(\hat M(s^N); s^N) < 0$.

**Theorem.** $\hat M$ is differentiable at $s^N$ with $\hat M'(s^N) = 0$, and the terms of trade $P^*(\hat M(s))$ and Foreign's welfare $\Gamma^*(P^*(\hat M(s))) + \Pi^*(P^*(\hat M(s)))$ have derivative $0$ in $s$ at $s^N$. Hence a small change of the subsidy away from its noncooperative level, with the tariff left to Home, has zero first-order effect on the terms of trade and on Foreign welfare.

## Related topics

- [An agreement on subsidies alone cannot improve on noncooperation](contracting-on-subsidies-alone-cannot-help.md): the source's Proposition 1 for general demand and supply, that an agreement fixing only the subsidy and leaving the tariff to Home does not raise expected global welfare above its noncooperative value.

## Sources

- H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete contracts", *American Economic Review* 100(1):394–419, 2010, <https://doi.org/10.1257/aer.100.1.394>: Section I.D, Proposition 1 and the explanation after it (p. 403), and the Appendix, proof of Proposition 1 (p. 416) (the import-volume formulation and the cross-partial $W_{ms}$). The source shows $W_{ms} = 0$ at the noncooperative policies and concludes $\hat M'(s^N) = 0$ from it, under its assumptions of increasing supplies, decreasing demands and $W(\tau, s)$ concave in $\tau$ and $s$ (Section I, pp. 397–399); the regularity at all prices, and the existence of $p(m; s)$ and $P^*(m)$ for all $m$ and $s$, are introduced here. Locators follow the published version.
