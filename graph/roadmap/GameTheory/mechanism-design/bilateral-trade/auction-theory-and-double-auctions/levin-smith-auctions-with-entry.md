# Auctions with costly entry

When potential bidders pay an entry cost before learning their values and enter by symmetric mixed strategies, bidders earn zero expected profit, an optimal mechanism for the seller uses no reserve above her own value and induces efficient entry, and unrestricted common-value auctions can attract excessive entry.

**Setting.** There are $N\geq2$ symmetric risk-neutral potential bidders. Each decides whether to enter by paying a cost $c>0$ before learning her value; entrants learn their values and the number of entrants, and then participate in a standard auction with reserve price $r\geq0$ and entry fee $e\geq0$ whose second stage has a symmetric increasing equilibrium. The seller's value is normalized to $0$. Entry costs are moderate: entry by one bidder is profitable, entry by all $N$ is not. Attention is restricted to the symmetric entry equilibrium, in which each potential bidder enters with probability $q\in(0,1)$.

**Theorem (Levin and Smith 1994).**

- In the symmetric entry equilibrium each potential bidder's expected profit is zero, so the seller's expected revenue equals the expected social surplus.
- In the independent-private-values case, a standard auction with reserve equal to the seller's value $0$ and no entry fee attains the welfare-maximizing entry probability in symmetric equilibrium, and is revenue maximizing. This is an optimal choice of terms, not a uniqueness claim about the reserve.
- With common values and neither a reserve price nor an entry fee, and under informational assumptions as in the source that leave entrants strictly positive information rents when rivals enter too, the equilibrium entry probability exceeds the welfare-maximizing one; adding potential bidders beyond the largest number at which all would enter can then lower expected revenue. Without such rents the excess can vanish: let $N=2$, $c=1/2$, and let one common value $V$, uniform on $[1/2,3/2]$, be observed by all entrants before a second-price auction. Bidding $V$ is the symmetric increasing equilibrium, a lone entrant earns $1$ on average and two entrants earn $0$, so indifference gives $q=1/2$, which exactly maximizes the surplus $1-(1-q)^2-q$.

## Expansion

- Write the indifference condition for the mixed entry probability $q$ and deduce zero expected profit, hence revenue equals surplus.
- Show that a reserve excluding some otherwise efficient trades can cause inefficiency for a given number of entrants, and that lowering it to $0$ while raising the entry fee so that bidders' surplus and entry stay unchanged then raises revenue. A reserve that excludes no trade, such as $1/2$ for values uniform on $[1,2]$, need not lower revenue.
- In the common-value case show that total surplus is concave in $q$ and, under the assumptions that leave entrants strictly positive rents against rivals, that the zero-profit entry condition places $q$ above the surplus maximizer.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Levin and J. L. Smith, Equilibrium in Auctions with Entry, American Economic Review 84(3) (1994) 585-599 (no verified DOI available).
- Related record: bibliographic entry for Levin and Smith (1994) in [the bibliography of P. Milgrom, Putting Auction Theory to Work](https://www.cambridge.org/core/books/abs/putting-auction-theory-to-work/bibliography/206CCC72C409E8AA0D096896D24B053E).
