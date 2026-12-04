# An informed zero-value reseller lets the seller extract the full surplus

Add to bidders $1, \dots, n$, whose values $\theta_i \in [0,1]$ are independent and privately known, a bidder $0$ known to have value $0$, and suppose that if bidder $0$ holds the object he observes all values and then makes a take-it-or-leave-it offer to one bidder. The mechanism that offers the object to bidder $0$ at the price $\mathbb{E}[\max_i \theta_i]$ has an equilibrium with revenue $\mathbb{E}[\max_i \theta_i]$, the expected first-best surplus, which no mechanism with voluntary participation can exceed. So with this resale procedure, misallocating the object to a bidder who values it at zero is optimal, even though values become known before resale. The construction is fragile: if with probability $\varepsilon > 0$ no resale opportunity arises, bidder $0$ refuses to buy at that price, and the mechanism earns nothing.

## Proof sketch

Holding the object, bidder $0$ offers it to the highest bidder at the price $\max_i \theta_i$, which that bidder accepts in an equilibrium of the resale stage, so bidder $0$ expects $\mathbb{E}[\max_i \theta_i]$ from resale and accepting the price leaves him indifferent; accepting is an equilibrium. No mechanism earns more: each bidder's expected payoff is nonnegative by voluntary participation, and the seller's revenue plus the bidders' payoffs is at most the expected value of the bidder who ends up with the object, at most $\mathbb{E}[\max_i \theta_i]$. If resale fails with probability $\varepsilon$, buying gives bidder $0$ an expected payoff $(1 - \varepsilon)\mathbb{E}[\max_i \theta_i]$ $- \mathbb{E}[\max_i \theta_i] < 0$ whenever $\mathbb{E}[\max_i \theta_i] > 0$, so he declines.

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)

## Proof depends on

None.

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 1, the zero-bidder example with observed values (p. 2), and footnote 5.
