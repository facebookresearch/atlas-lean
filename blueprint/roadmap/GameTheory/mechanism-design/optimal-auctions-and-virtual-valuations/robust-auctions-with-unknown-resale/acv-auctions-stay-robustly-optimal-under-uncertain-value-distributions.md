# ACV auctions stay robustly optimal under uncertain value distributions

In the model of [auctions with unknown resale](auctions-with-unknown-resale-and-the-robust-revenue-problem.md), let each bidder's distribution be known only to lie in a family $\mathcal{F}_i$ of distributions on $[0,1]$, and let the seller solve

$$\max_\Gamma\ \inf_{v,\ F_1 \in \mathcal{F}_1, \dots, F_n \in \mathcal{F}_n} \mathrm{Rev}(\Gamma, v, F_1, \dots, F_n),$$

where $\mathrm{Rev}(\Gamma, v, F_1, \dots, F_n)$ is the supremum expected revenue over Bayes–Nash equilibria of $\Gamma$ under the resale procedure $v$ and the distributions $F_i$. Suppose each $\mathcal{F}_i$ has a lowest member $\underline F_i$, first-order stochastically dominated by every other member, and that $\underline F_1, \dots, \underline F_n$ have continuous densities and satisfy the assumptions (A1)–(A3) of the [robust optimality of ACV auctions](an-ausubel-cramton-vickrey-auction-with-recursive-reserves-is-robustly-optimal.md). Then this problem is solved by the ACV auction whose reserves are the recursive reserves computed from $\underline F_1, \dots, \underline F_n$.

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)
- [An Ausubel–Cramton–Vickrey auction with recursive reserves is robustly optimal](an-ausubel-cramton-vickrey-auction-with-recursive-reserves-is-robustly-optimal.md)

## Proof depends on

None.

## Expansion

The source proves it in its Online Appendix. The source's outline: the lowest distributions together with Bertrand resale are a worst case for the seller. A good expansion

- proves that the optimal ACV auction for $\underline F_1, \dots, \underline F_n$ earns at least $\bar R_n$ under truthful bidding when values are drawn from any first-order dominating distributions, a revenue monotonicity that fails for an arbitrary ACV auction; and
- combines it with the robust optimality of ACV auctions at the lowest distributions and with truthful bidding surviving any resale.

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 5.2, Proposition 1 (p. 18) and footnote 19.
