# The first-price auction has the largest revenue guarantee among standard auctions

Let a mechanism be [standard](revenue-guarantees-and-standard-auctions.md) and suppose that, in its symmetric, strictly monotone pure-strategy equilibrium $\beta$ in the independent private-values model, the lowest signal has non-negative interim expected surplus, assumed here. Then $\beta$ is an equilibrium in the maximum signal model with revenue at most $R^{\mathrm{FPA}}$, so every revenue guarantee of the mechanism is at most $R^{\mathrm{FPA}}$. In the first-price auction, $R^{\mathrm{FPA}}$ equals the [minimum revenue](../first-price-auctions-under-all-information-structures/minimum-revenue-of-the-first-price-auction.md) across information structures and equilibria in which no bidder bids, with positive probability, where he is sure to bid above his value.

## Proof sketch

By [strategic equivalence](standard-auctions-are-strategically-equivalent-on-the-maximum-signal-model.md), $\beta$ is an equilibrium in $\mathcal S^*$, where it induces the same allocation and interim payments as in the private-values model. There, revenue equivalence and the non-negative surplus of the lowest type bound its revenue by that of the efficient first-price auction equilibrium, whose lowest type has zero surplus and whose revenue is the expected second-highest value $R^{\mathrm{FPA}}$. In the first-price auction the monotone equilibrium on $\mathcal S^*$ is the one attaining the minimum winning bids, so the minimum revenue is $R^{\mathrm{FPA}}$.

## Depends on

- [Revenue guarantees and standard auctions](revenue-guarantees-and-standard-auctions.md)

## Proof depends on

- [Standard auctions are strategically equivalent on the maximum signal model](standard-auctions-are-strategically-equivalent-on-the-maximum-signal-model.md)
- [Minimum revenue of the first-price auction](../first-price-auctions-under-all-information-structures/minimum-revenue-of-the-first-price-auction.md)

## Sources

- Dirk Bergemann, Benjamin Brooks and Stephen Morris, "Revenue Guarantee Equivalence", American Economic Review 109(5) (2019), 1911–1929, doi:10.1257/aer.20180773, Section III.A, Proposition 1 and equation (4), and Section III.B, Theorem 1 and its proof (pp. 1920–1923).
