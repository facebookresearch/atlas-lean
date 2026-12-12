# Ascending proxy auction outcomes are in the core

In the ascending proxy package auction, when every bidder instructs her proxy truthfully, the outcome converges, as bid increments vanish, to a core outcome relative to true values; when bidders are substitutes it coincides with the Vickrey outcome.

**Setting.** Items $G$, bidders $N$, valuations $v_i$, coalitional values $w$ and the core are as in [Vickrey outcome in the core iff bidders are substitutes](ausubel-milgrom-vickrey-core.md). In the ascending proxy auction with increment $\varepsilon>0$, each bidder reports a valuation to a proxy agent; bids are package bids, each bidder's bids are mutually exclusive, and in every round the seller provisionally accepts a revenue-maximizing collection of compatible bids. In each round, a proxy whose bidder is not provisionally winning raises by $\varepsilon$ its bid on a package that maximizes reported value minus current bid price, provided this surplus is nonnegative. The auction ends when no proxy raises a bid. Straightforward bidding means every bidder reports her true valuation.

**Theorem (Ausubel and Milgrom 2002).**

- Under straightforward bidding, the payoff vector of the final allocation and payments converges, as $\varepsilon\to0$, to a point of the core of $w$.
- If in addition bidders are substitutes, the limit payoff vector equals the Vickrey payoff vector, and straightforward bidding is then an equilibrium of the proxy auction.

## Expansion

- Show that at termination no coalition of bidders together with the seller can find an allocation and payments that every member weakly prefers, up to an error proportional to $\varepsilon$ and the number of bidders.
- Deduce that the limit payoff vector satisfies all core inequalities.
- Under bidders-are-substitutes, show that each bidder's limit payoff is at least her Vickrey payoff, and use the core bound that payoffs never exceed Vickrey payoffs to obtain equality.

## Depends on

- [Vickrey outcome in the core iff bidders are substitutes](ausubel-milgrom-vickrey-core.md)

## Proof depends on

- [Vickrey outcome in the core iff bidders are substitutes](ausubel-milgrom-vickrey-core.md)

## Sources

- L. M. Ausubel and P. Milgrom, Ascending Auctions with Package Bidding, Frontiers of Theoretical Economics 1(1) (2002): [doi:10.2202/1534-5955.1019](https://doi.org/10.2202/1534-5955.1019).
