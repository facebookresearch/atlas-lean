# Ascending proxy auction outcomes are in the core

In the ascending proxy package auction, when every bidder instructs her proxy truthfully, every limit of the outcomes as bid increments vanish is a core outcome relative to true values; when the coalitional values are submodular in the set of bidders, the limit is the Vickrey outcome.

**Setting.** Items $G$, bidders $N$, valuations $v_i$, coalitional values $w$ and the core are as in [Vickrey outcome in the core iff bidders are substitutes](ausubel-milgrom-vickrey-core.md). In the ascending proxy auction with increment $\varepsilon>0$, each bidder reports a valuation to a proxy agent; bids are package bids, each bidder's bids are mutually exclusive, and the current bid price of every package starts at $0$. Only submitted bids, which are positive, can win, so at first nobody is provisionally winning. In every round the seller provisionally accepts a revenue-maximizing collection of compatible submitted bids, with ties broken by a fixed rule. In each round, a proxy whose bidder is not provisionally winning raises by $\varepsilon$ its bid on a package that maximizes reported value minus current bid price, provided the raised bid does not exceed the reported value. The auction ends when no proxy raises a bid. (If zero bids could win, a tie could give two unit-demand bidders the wrong items at the start, and neither proxy would ever raise.) Straightforward bidding means every bidder reports her true valuation.

**Theorem (Ausubel and Milgrom 2002).**

- Under straightforward bidding, every limit point, as $\varepsilon\to0$, of the payoff vectors of the final allocations and payments lies in the core of $w$.
- If in addition $w$ is submodular in the set of bidders, as it is for gross-substitutes valuations, the payoff vectors converge to the Vickrey payoff vector, and straightforward bidding is an equilibrium of the proxy auction in the limit of vanishing increments. This does not make truthful reporting an exact equilibrium for a fixed $\varepsilon>0$.

## Expansion

- Show that at termination no coalition of bidders together with the seller can find an allocation and payments that every member weakly prefers and some member strictly prefers, up to an error proportional to $\varepsilon$ and the number of bidders.
- Deduce that every limit point of the payoff vectors satisfies all core inequalities.
- Under submodularity of $w$, show that each bidder's limit payoff is at least her Vickrey payoff, and use the core bound that payoffs never exceed Vickrey payoffs to obtain equality.

## Depends on

- [Vickrey outcome in the core iff bidders are substitutes](ausubel-milgrom-vickrey-core.md)

## Proof depends on

- [Vickrey outcome in the core iff bidders are substitutes](ausubel-milgrom-vickrey-core.md)

## Sources

- L. M. Ausubel and P. Milgrom, Ascending Auctions with Package Bidding, Frontiers of Theoretical Economics 1(1) (2002): [doi:10.2202/1534-5955.1019](https://doi.org/10.2202/1534-5955.1019).
