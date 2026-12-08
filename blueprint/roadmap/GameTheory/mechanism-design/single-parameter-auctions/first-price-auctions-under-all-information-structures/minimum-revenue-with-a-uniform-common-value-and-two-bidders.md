# Minimum revenue with a uniform common value and two bidders

In a [first-price auction](first-price-auctions-with-general-information-structures.md) with two bidders who share a common value uniformly distributed on $[0, 1]$, every equilibrium under every information structure has revenue at least $1/6$ and a winning-bid distribution that first-order stochastically dominates the uniform distribution on $[0, 1/3]$. Both bounds are attained when the bidders' signals are independent draws from the distribution function $F(s) = \sqrt{s}$ on $[0, 1]$, the value is $v = \max\{s_1, s_2\}$, and each bidder bids $s_i/3$; then the winning bid is $v/3$ and each bidder is indifferent among all bids between his equilibrium bid and $1/3$.

## Proof sketch

Here $\alpha(v)$ is the common value, $Q$ is uniform on $[0, 1]$, and the [minimum winning-bid function](the-minimum-winning-bid-function.md) is $\underline\beta(w) = w^{-1/2}\int_0^w x\,\tfrac12 x^{-1/2}\,dx = w/3$, so $\underline H(b) = \min\{3b, 1\}$ and $\underline R = 1/6$. With $F = Q^{1/2}$, the construction of [the attaining information structure](an-information-structure-attaining-the-minimum-winning-bids.md) is the one described.

## Depends on

- [First-price auctions with general information structures](first-price-auctions-with-general-information-structures.md)

## Proof depends on

- [The minimum winning-bid distribution is a tight lower bound](the-minimum-winning-bid-distribution-is-a-tight-lower-bound.md)
- [Minimum revenue of the first-price auction](minimum-revenue-of-the-first-price-auction.md)

## Sources

- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "First-Price Auctions with General Information Structures: Implications for Bidding and Revenue", Econometrica 85(1) (2017), 107–143, doi:10.3982/ECTA13958, Section 3 (pp. 111–115), with Theorem 1 and Corollary 1 (p. 117).
