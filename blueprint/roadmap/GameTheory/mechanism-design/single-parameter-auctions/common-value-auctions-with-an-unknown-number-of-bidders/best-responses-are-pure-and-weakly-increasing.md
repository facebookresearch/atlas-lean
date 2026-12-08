# Best responses are pure and weakly increasing

In a [Poisson common-value first-price auction](poisson-common-value-first-price-auctions.md), every best response to any strategy is pure and weakly increasing in the signal.

## Proof sketch

For bids $b < b'$ and signals $s < s'$, $U(b \mid s; \beta) \le U(b' \mid s; \beta)$ implies $U(b \mid s'; \beta) < U(b' \mid s'; \beta)$: in state $\ell$ any bid above $v_\ell$ loses money and winning probabilities are positive, so preferring $b'$ requires a gain in state $h$, whose weight rises strictly with the signal by the monotone likelihood ratio property. Strict single crossing makes best responses pure and monotone.

## Depends on

- [Poisson common-value first-price auctions](poisson-common-value-first-price-auctions.md)

## Proof depends on

None.

## Sources

- Stephan Lauermann and Andre Speit, "Bidding in Common-Value Auctions With an Unknown Number of Competitors", Econometrica 91(2) (2023), 493–527, doi:10.3982/ECTA17793, Section 3.1, Lemma 1, and Appendix A.1 (pp. 496, 510).
