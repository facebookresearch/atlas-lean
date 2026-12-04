# Large auctions have no equilibrium

In a [Poisson common-value first-price auction](poisson-common-value-first-price-auctions.md), for all sufficiently large expected numbers of bidders $\eta$, no equilibrium exists.

## Proof sketch

Fix $s_1 < \breve s$ and choose $s_2 \in (s_1, \breve s)$ close enough to $\breve s$. If $\beta(s_1) = \beta(s_2) = b_p$, then for large $\eta$ either $b_p$ is not individually rational for the lowest signal of its pool, or the highest signal of the pool strictly gains by bidding marginally above $b_p$: the blessing from winning the tie-break at $b_p$, compared with [overbidding the pool](pooling-bids-bless-low-signals-and-curse-high-signals.md), is weaker than the change in the signal inference across the pool. If $\beta(s_1) < \beta(s_2)$, then, as for [the strictly increasing case](large-auctions-have-no-strictly-increasing-equilibrium.md), a low signal strictly prefers some bid between $\beta(s_1)$ and $\beta(s_2)$, where the conditional expected value is much higher. Both cases fail for large $\eta$, and by [monotonicity of best responses](best-responses-are-pure-and-weakly-increasing.md) they cover every weakly increasing strategy.

## Depends on

- [Poisson common-value first-price auctions](poisson-common-value-first-price-auctions.md)

## Proof depends on

- [Best responses are pure and weakly increasing](best-responses-are-pure-and-weakly-increasing.md)
- [Pooling bids bless low signals and curse high signals](pooling-bids-bless-low-signals-and-curse-high-signals.md)
- [Large auctions have no strictly increasing equilibrium](large-auctions-have-no-strictly-increasing-equilibrium.md)

## Sources

- Stephan Lauermann and Andre Speit, "Bidding in Common-Value Auctions With an Unknown Number of Competitors", Econometrica 91(2) (2023), 493–527, doi:10.3982/ECTA17793, Section 4.3, Proposition 2, and Appendix A.4, Lemma 9 and Sections A.4.1–A.4.3 (pp. 501, 516–518).
