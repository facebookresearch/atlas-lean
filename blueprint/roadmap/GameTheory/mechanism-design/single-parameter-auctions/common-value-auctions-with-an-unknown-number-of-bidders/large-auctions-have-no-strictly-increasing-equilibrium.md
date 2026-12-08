# Large auctions have no strictly increasing equilibrium

In a [Poisson common-value first-price auction](poisson-common-value-first-price-auctions.md), for all sufficiently large expected numbers of bidders $\eta$, no strictly increasing equilibrium exists.

## Proof sketch

Take signals $s < s' < s'' < \breve s$. For large $\eta$, by [the U-shaped inference](the-inference-from-winning-is-u-shaped.md) the likelihood ratio of winning at $\beta(s')$ exceeds that at $\beta(s'')$ by any factor, so the expected value conditional on winning with the lower bid is much higher. If $\beta(s'')$ is individually rational for $s''$, then $\beta(s')$ lies strictly below the expected value conditional on winning there, and competition gives a bidder with signal $s$ a profitable deviation from $\beta(s)$ to $\beta(s')$, so $\beta$ is not an equilibrium.

## Depends on

- [Poisson common-value first-price auctions](poisson-common-value-first-price-auctions.md)

## Proof depends on

- [Best responses are pure and weakly increasing](best-responses-are-pure-and-weakly-increasing.md)
- [The inference from winning is U-shaped](the-inference-from-winning-is-u-shaped.md)

## Sources

- Stephan Lauermann and Andre Speit, "Bidding in Common-Value Auctions With an Unknown Number of Competitors", Econometrica 91(2) (2023), 493–527, doi:10.3982/ECTA17793, Section 3.3, Proposition 1, and Appendix A.2, Lemmas 5–6 (pp. 499, 511–513).
