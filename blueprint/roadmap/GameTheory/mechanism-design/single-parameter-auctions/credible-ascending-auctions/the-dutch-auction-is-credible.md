# The Dutch auction is credible

In the auction setting of the [credible-protocol framework](../credible-static-auctions/credible-protocols.md), in a *Dutch auction* each bidder privately sees a sequence of falling prices and may claim the object at the current price; the first claim wins at that price and ends the auction, and a bidder who claims at a price wins and pays it. Fix bidders' strategies, so that bidder $i$ of type $\theta_i$ claims at a price $p_i(\theta_i)$. Then following the rules yields revenue $\max_i p_i(\theta_i)$ at every type profile, no safe deviation makes any bidder pay more than $p_i(\theta_i)$, and so the rule-following revenue first-order stochastically dominates that of every safe deviation: the Dutch auction is credible. It is neither static nor strategy-proof.

## Proof sketch

A safe deviation must give each bidder an observation he could have under the rules: a falling sequence of prices, then either a win at the price he claimed or a loss. Bidder $i$ claims only when the price he sees reaches $p_i(\theta_i)$, so he pays at most $p_i(\theta_i)$; a bidder who claims and is told he lost, or who pays without winning, observes something impossible under the rules, and since there is one object at most one bidder wins and pays. Hence every safe deviation earns at most $\max_i p_i(\theta_i)$ at each profile, which is what following the rules earns.

## Depends on

- [Credible protocols](../credible-static-auctions/credible-protocols.md)
- [Static auction protocols in the private values model](../credible-static-auctions/static-auction-protocols-in-the-private-values-model.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.3 (p. 445).
