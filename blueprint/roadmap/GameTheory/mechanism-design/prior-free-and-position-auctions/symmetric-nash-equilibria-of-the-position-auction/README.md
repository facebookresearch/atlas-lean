# Symmetric Nash equilibria of the position auction

In the position auction with complete information, strictly decreasing positive click-through rates, more advertisers than slots and values decreasing along the slots, bids form a symmetric Nash equilibrium exactly when each slot's bid lies between a lower and an upper recursion, the lower recursion gives the minimal locally envy-free prices, and the upper recursion gives exactly the largest revenue over all Nash equilibria.

## Idea

Moving up a slot costs the bid of its occupant, while moving down costs only the price that occupant pays, so pure Nash equilibrium constraints are asymmetric. Requiring that each advertiser prefer his slot at the prices actually paid in every slot gives the symmetric Nash equilibria. These are the competitive (supporting) prices of the Shapley–Shubik assignment game for the values $v_a x_s$; separability of clicks and values turns that linear program into explicit recursions.

## Statements

- [Upper and lower recursions bound equilibrium bids and revenue](upper-and-lower-recursions-bound-equilibrium-bids-and-revenue.md): the main statement.
- [Nash and symmetric Nash equilibrium prices of the position auction](nash-and-symmetric-nash-equilibrium-prices-of-the-position-auction.md): the two equilibrium notions.
- [Structure of symmetric Nash equilibria of the position auction](structure-of-symmetric-nash-equilibria-of-the-position-auction.md): efficiency, monotone prices and one-step verification.
- [Equilibrium prices bound advertisers' values](equilibrium-prices-bound-advertisers-values.md): bounds on values from observed prices.
- [Quality-weighted position auction](quality-weighted-position-auction.md): the extension to ad quality.
- [Minimal-perturbation program for position auction prices](minimal-perturbation-program-for-position-auction-prices.md): fitting observed prices to the equilibrium conditions.

## Sources

- Hal R. Varian, "Position Auctions", International Journal of Industrial Organization 25(6) (2007), 1163–1178, doi:10.1016/j.ijindorg.2006.10.002 (available online 16 November 2006), Sections 1–8 and 10.
