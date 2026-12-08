# Affiliated revenue guarantees of the first-price and second-price auctions

Consider the setting of [revenue guarantees and standard auctions](revenue-guarantees-and-standard-auctions.md) with common values, $v_1 = \dots = v_N$ almost surely, and suppose the distribution of the common value has a density, assumed here. A symmetric common-value information structure is *affiliated* if each signal set is $\mathbb{R}$, the signal profile has a density $f$ that is log-supermodular, and the interim expected value $w(s)$ is continuous and weakly increasing in every coordinate. In the second-price auction the high bidder wins and pays the second-highest bid. For the first-price or second-price auction, a number $R$ is an *affiliated revenue guarantee* if revenue is at least $R$ in every symmetric, strictly monotone pure-strategy equilibrium under every symmetric affiliated information structure whose marginal on values is $\mu$.

Then the maximum signal model is symmetric and affiliated, and both auctions have symmetric, strictly monotone pure-strategy equilibria on it with revenue $R^{\mathrm{FPA}}$. Hence every affiliated revenue guarantee of either auction is at most $R^{\mathrm{FPA}}$. Restricting further to equilibria in which no bidder bids, with positive probability, where he is sure to bid above his value, the affiliated revenue guarantee of the first-price auction is exactly $R^{\mathrm{FPA}}$.

## Proof sketch

With common values the maximum signal model has independent signals drawn from $F = Q^{1/N}$, which has a density, and value function $w(s) = \max_i s_i$, which is continuous and increasing, so it is affiliated. The private-values equilibria of both auctions are symmetric and strictly monotone, and by [strategic equivalence](standard-auctions-are-strategically-equivalent-on-the-maximum-signal-model.md) they remain equilibria on the maximum signal model with the private-values revenue, the expected second-highest signal $R^{\mathrm{FPA}}$. The matching lower bound for the first-price auction is the [minimum revenue](../first-price-auctions-under-all-information-structures/minimum-revenue-of-the-first-price-auction.md) over all information structures.

## Depends on

- [Revenue guarantees and standard auctions](revenue-guarantees-and-standard-auctions.md)

## Proof depends on

- [Standard auctions are strategically equivalent on the maximum signal model](standard-auctions-are-strategically-equivalent-on-the-maximum-signal-model.md)
- [Minimum revenue of the first-price auction](../first-price-auctions-under-all-information-structures/minimum-revenue-of-the-first-price-auction.md)

## Sources

- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "Revenue Guarantee Equivalence", American Economic Review 109(5) (2019), 1911–1929, doi:10.1257/aer.20180773, Section IV.A, the definitions of affiliated information structures and affiliated revenue guarantees and Step 1 of the proof of Theorem 2 (pp. 1925–1926).
