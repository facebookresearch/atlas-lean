# Efficiency of large private-value auctions

In discriminatory and uniform-price auctions of many identical units among many unit-demand bidders with independent private values, equilibria in undominated strategies become efficient as the market grows with a fixed ratio of units to bidders.

**Setting.** For each $n$ there are $n$ risk-neutral bidders and $k_n$ identical units with $k_n/n\to\kappa\in(0,1)$. Each bidder wants at most one unit and has a private value drawn independently from a distribution on $[0,1]$; bidders may be asymmetric, with distributions taken from a family whose densities are bounded above and bounded away from zero on $[0,1]$. In the discriminatory auction the $k_n$ highest bidders win and pay their bids; in the uniform-price auction they win and pay a common price equal to the highest losing bid.

**Theorem (Swinkels 2001).** Under these regularity conditions, for both auction formats and for every sequence of Bayes–Nash equilibria in non-weakly dominated strategies, the expected realized surplus divided by the expected maximal surplus tends to $1$ as $n\to\infty$; equivalently, the expected efficiency loss per bidder tends to $0$.

## Expansion

- For an equilibrium in strategies that are not weakly dominated, show that the probability that a single bidder is pivotal for the cutoff between winning and losing bids vanishes as the market grows. The cutoff is meant and not the payment, which a winner in the discriminatory auction always sets herself. Without the restriction to undominated strategies the claim fails: in the uniform-price auction preassigned bidders can bid above all values while the others bid zero.
- Deduce that the allocation concentrates: bidders whose values are above the competitive price and bounded away from it win, and those below lose, up to a vanishing expected share. The bids themselves need not converge to the competitive price, since truthful bidding is weakly dominant in the uniform-price auction.
- Bound the surplus lost by misallocations to bidders near the competitive price and show it is negligible relative to total surplus, which is of order $n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. M. Swinkels, [Efficiency of Large Private Value Auctions](https://1.618034.com/blog-data/pdfs/references/swinkels-econometrica-2001A.pdf), Econometrica 69(1) (2001), 37–68.
