# Without information revelation a posted price beats the Vickrey auction

Suppose bidders learn nothing about each other after the auction beyond what the auction outcome reveals, so that any resale is a trade run by a Bayesian incentive-compatible and individually rational mechanism under the beliefs left by the auction. Take two bidders: bidder 1's value is $1$ for sure, and bidder 2's value is $1/3$ or $2/3$ with probability $1/2$ each, privately known. For $0 < \varepsilon < 1/3$ consider the must-sell mechanism that offers the object to bidder 1 at the price $2/3 - \varepsilon$ and, if he rejects, gives it to bidder 2 for free. Under every such resale procedure, bidder 1 buys in every equilibrium, so the revenue is $2/3 - \varepsilon$, more than the expected revenue $1/2$ of the Vickrey auction under truthful bidding. So the conclusion that robustness to resale calls for no misallocation relies on information being revealed after the auction.

## Proof sketch

If bidder 1 rejects, bidder 2 holds the object and bidder 1 has learned nothing about bidder 2's value, so in resale bidder 1 is a buyer of value $1$ facing a seller whose cost is $c_L = 1/3$ or $c_H = 2/3$ with probability $1/2$ each. Let a resale mechanism give trade probabilities $q_L, q_H \in [0,1]$ and payments $t_L, t_H$ to bidder 2. Individual rationality of the high cost gives $t_H \ge \tfrac23 q_H$, and incentive compatibility of the low cost gives $t_L - \tfrac13 q_L \ge t_H - \tfrac13 q_H \ge \tfrac13 q_H$. Hence bidder 1's expected resale payoff is $\tfrac12(q_L - t_L) + \tfrac12(q_H - t_H)$ $\le \tfrac12(q_L - \tfrac13 q_L - \tfrac13 q_H)$ $+ \tfrac12(q_H - \tfrac23 q_H) = \tfrac13 q_L \le \tfrac13$. Buying gives him $1 - (2/3 - \varepsilon) = 1/3 + \varepsilon$, and after buying no resale can give him more than his value $1$, since bidder 2's value is lower. So he buys in every equilibrium. In the Vickrey auction under truthful bidding bidder 1 wins and pays bidder 2's value, $1/2$ in expectation.

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)

## Proof depends on

None.

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 5.1, the two-bidder example (pp. 17–18).
