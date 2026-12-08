# Simultaneous first-price auctions have Bayesian price of anarchy at most 2

In a [simultaneous first-price auction](simultaneous-item-auctions-and-the-bayesian-price-of-anarchy.md) with independently drawn subadditive valuations, every Bayes–Nash equilibrium has expected welfare at least half the expected optimal welfare: the Bayesian price of anarchy is at most $2$.

## Proof sketch

Each bidder $i$ considers a deviation: draw a fictitious profile $v^*_{-i}$ of the others, target the set $\mathrm{OPT}_i$ of the optimal allocation for $(v_i, v^*_{-i})$, and bid on it as in [the random-bid lemma](random-bids-against-a-price-distribution-secure-half-the-value.md) against the distribution of the others' highest bids there. The equilibrium utility is at least that of the deviation, so it is at least half of $v_i(\mathrm{OPT}_i)$ minus the expected highest competing bids on that set. Summing over bidders, relabeling the independent fictitious draws as real ones, and using that the optimal sets partition the items, total utility is at least half the optimal welfare minus total revenue; since welfare is at least utility plus revenue, the bound follows.

## Depends on

- [Simultaneous item auctions and the Bayesian price of anarchy](simultaneous-item-auctions-and-the-bayesian-price-of-anarchy.md)

## Proof depends on

- [Random bids against a price distribution secure half the value](random-bids-against-a-price-distribution-secure-half-the-value.md)

## Sources

- Michal Feldman, Hu Fu, Nick Gravin and Brendan Lucier, "Simultaneous Auctions are (almost) Efficient", Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013), 201–210, doi:10.1145/2488608.2488634, Section 4, Theorem 4 and its proof (pp. 205–206).
