# Reserve prices gain exponentially little under worst-case resale

In the model of [auctions with unknown resale](auctions-with-unknown-resale-and-the-robust-revenue-problem.md), suppose every bidder's distribution is regular, with [virtual valuation](../virtual-value.md) $\nu_i$ increasing and $r_i = \nu_i^{-1}(0)$, and that $F_i(r_j) \le c < 1$ for all bidders $i, j$. Then the expected revenue of an optimal auction under the Bertrand resale procedure exceeds the expected revenue of the Vickrey auction with no reserve under truthful bidding by at most $n\,c^{\,n-1}$. So the gain from reserves vanishes exponentially in the number of bidders when the bound $c$ holds uniformly, and it can be small even for a fixed number of bidders when every $F_i(r_j)$ is close to $0$.

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)
- [Virtual valuation](../virtual-value.md)

## Proof depends on

None.

## Expansion

The source proves it in its Online Appendix. A good expansion bounds the optimal revenue by the relaxed optimum of expected virtual surplus under Bertrand resale, which uses only regularity, and bounds its difference from the Vickrey revenue by the event that the highest value lies below some $r_j$, which has probability at most $n\,c^{\,n-1}$ under the assumption.

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 5.2, Proposition 3(a), footnote 21 and the remark after it (pp. 19–20).
