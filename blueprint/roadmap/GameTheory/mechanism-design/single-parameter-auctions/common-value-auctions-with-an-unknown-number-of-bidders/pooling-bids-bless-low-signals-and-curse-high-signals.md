# Pooling bids bless low signals and curse high signals

Let $\beta$ be a weakly increasing strategy in a [Poisson common-value first-price auction](poisson-common-value-first-price-auctions.md) with a pooling bid $b_p$, chosen by a nondegenerate interval of signals $[\sigma_-, \sigma_+]$. If $\sigma_+ \le \breve s$, then

$$
\mathbb E[v \mid s_{(1)} \le \sigma_-] > \mathbb E[v \mid \text{win with } b_p; \beta] > \mathbb E[v \mid s_{(1)} \le \sigma_+],
$$

and if $\sigma_- \ge \breve s$ the reverse strict inequalities hold.

## Proof sketch

Winning at $b_p$ requires no rival above the pool and winning a uniform tie-break among the rivals in the pool, which is more likely when fewer rivals have pool signals. Below $\breve s$ pool signals are more likely in state $\ell$, so winning the tie-break is good news relative to just overbidding the pool, and above $\breve s$ it is bad news.

## Depends on

- [Poisson common-value first-price auctions](poisson-common-value-first-price-auctions.md)

## Proof depends on

- [The inference from winning is U-shaped](the-inference-from-winning-is-u-shaped.md)

## Sources

- Stephan Lauermann and Andre Speit, "Bidding in Common-Value Auctions With an Unknown Number of Competitors", Econometrica 91(2) (2023), 493–527, doi:10.3982/ECTA17793, Section 4.1, Lemma 3, and Appendix A.3.2 (pp. 500, 514).
