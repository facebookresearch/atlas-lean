# Bounded-bundle combinatorial auctions admit weakly balanced item prices

For combinatorial auctions in [the posted-price model](posted-price-mechanisms-for-general-feasibility-constraints.md) in which every agent can get at most $d$ items, there are [weakly $(1, 1, d - 1)$-balanced](balanced-pricing-rules.md) item prices that are *static* (prices depend on the partial allocation only through feasibility), *anonymous* (independent of the agent) and *order oblivious* (requiring no processing order), and a $(4d - 2 + \varepsilon)$-approximate posted-price mechanism can be computed with $\mathrm{poly}(n, m, 1/\varepsilon)$ demand queries, with $\varepsilon$ an additive error due to sampling.

## Depends on

- [Posted-price mechanisms for general feasibility constraints](posted-price-mechanisms-for-general-feasibility-constraints.md)
- [Balanced pricing rules](balanced-pricing-rules.md)

## Proof depends on

- [Weakly balanced prices yield prophet inequalities](weakly-balanced-prices-yield-prophet-inequalities.md)

## Remarks

The source's claims beyond the statement above. Theorem 4.1 (p. 551) prints the approximation factor as "$(4d - 2 - \varepsilon)$"; this page follows Theorem 1.6 (p. 545), which gives "$(4k - 2 + \varepsilon)$" for MPH-$k$ valuations (bundle size at most $d$ being MPH-$d$).

## Sources

- Paul Dütting, Michal Feldman, Thomas Kesselheim and Brendan Lucier, "Prophet Inequalities Made Easy: Stochastic Optimization by Pricing Nonstochastic Inputs", SIAM Journal on Computing 49(3) (2020), 540–582, doi:10.1137/20M1323850, Section 1.4, Theorem 1.6 (p. 545), Section 4, Theorem 4.1 and its proof (pp. 551–552), and Appendix C (pp. 562–565).
