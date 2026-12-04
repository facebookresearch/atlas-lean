# Posted prices approximate Bayesian welfare for XOS buyers

Let $F$ be a product distribution over profiles of [XOS valuations](xos-valuations-and-additive-representatives.md), given by sample access, with black-box access to a welfare-maximization algorithm $\mathcal A$ and to an XOS oracle returning additive representatives. For every $\varepsilon > 0$, item prices can be computed in time polynomial in $m$, $n$ and $1/\varepsilon$ such that, for every arrival order, the expected welfare of the [sequential posted-price mechanism](sequential-posted-price-mechanisms.md) is at least

$$
\tfrac12\, \mathbb E_{v \sim F}\big[ \mathrm{SW}(\mathcal A(v)) \big] - \varepsilon.
$$

## Proof sketch

Estimate each $\mathbb E[\mathrm{SW}_j(v)]$ by sampling profiles, running $\mathcal A$ and querying additive representatives; with enough samples all estimates are within $\delta$ of the [balanced prices](half-of-the-expected-item-contributions-are-balanced-prices.md) with high probability, and the lemma bounds the loss by $m\delta$ plus the failure probability.

## Depends on

- [XOS valuations and additive representatives](xos-valuations-and-additive-representatives.md)
- [Sequential posted-price mechanisms](sequential-posted-price-mechanisms.md)

## Proof depends on

- [Half of the expected item contributions are balanced prices](half-of-the-expected-item-contributions-are-balanced-prices.md)

## Sources

- Michal Feldman, Nick Gravin and Brendan Lucier, "Combinatorial Auctions via Posted Prices", Proceedings of the 26th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2015), 123–135, doi:10.1137/1.9781611973730.10, Section 3, Theorem 3.1, and Appendix A, details of the proof of Theorem 3.1 (pp. 127–128, 132–133).
