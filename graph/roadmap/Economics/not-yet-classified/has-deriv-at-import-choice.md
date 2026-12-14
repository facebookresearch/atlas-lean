# Subsidy constraints leave the terms of trade unchanged to first order

In a
Horn–Maggi–Staiger model, Home has the demand $d(p; \alpha)$ at the consumer price $p$, with the
demand shifter $\alpha$, the supply $X(q)$ at the producer price $q$, the consumer surplus
$\Gamma(p)$ and the profit $\Pi(q)$; Foreign has the supply $X^*$, the demand $d^*$, the consumer
surplus $\Gamma^*$ and the profit $\Pi^*$ at the world price. A state $(\sigma, \gamma, \alpha)$
consists of the production externality $\sigma$, the consumption externality $\gamma$ and the
demand shifter $\alpha$. Fix a state with $\sigma > 0$ and $\gamma > 0$, and suppose that the
subsidy is constrained to a value $s$ while Home chooses the tariff. Write Home's choice through
its import volume $m$: let $p(m; s)$ be the Home consumer price with $d(p; \alpha) - X(p + s) = m$,
and $P^*(m)$ the world price at which Foreign exports $m$, $E^*(P^*(m)) = m$, where
$E^* = X^* - d^*$ is Foreign's export supply, both taken to exist for all $m$ and $s$. Home's
welfare is

$$
W(m; s) = \Gamma(p) + \Pi(p + s) + \bigl(p - P^*(m)\bigr) m - (s - \sigma) X(p + s) -
  \gamma\, d(p; \alpha), \qquad p = p(m; s),
$$

the tariff being $p(m; s) - P^*(m)$. Suppose that $d(\cdot; \alpha)$, $X$ and $E^*$ are twice
continuously differentiable with $d' < 0$, $X' > 0$ and $E^{*\prime} > 0$ at all prices; that for
each $s$ in a neighborhood of $s^N = \sigma - \gamma$, among the import volumes at which the
consumer, producer and world prices are positive, a unique one $\hat M(s)$ maximizes $W(\cdot; s)$;
and that $\partial^2 W / \partial m^2 (\hat M(s^N); s^N) < 0$. Then $\hat M$ is differentiable at
$s^N$ with $\hat M'(s^N) = 0$, and the terms of trade $P^*(\hat M(s))$ and Foreign's welfare
$\Gamma^*(P^*(\hat M(s))) + \Pi^*(P^*(\hat M(s)))$ have the derivative $0$ in $s$ at $s^N$.

## Sources

- H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete contracts", American Economic Review 100 (2010), 394–419 (read in the published article as posted by R. W. Staiger at Dartmouth College), Section I.D, the explanation after Proposition 1 (p. 403), and the Appendix, proof of Proposition 1 (p. 416), which shows $W_{Ms} = 0$ at the noncooperative policies and concludes $\hat M'(s^N) = 0$ from it, under the source's assumptions of increasing supplies, decreasing demands and $W(\tau, s)$ concave in $\tau$ and $s$ (Section I, pp. 397–399); the regularity at all prices, and the existence of $p(m; s)$ and $P^*(m)$ for all $m$ and $s$, are introduced here.
