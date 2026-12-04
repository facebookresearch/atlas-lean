# Ausubel–Cramton–Vickrey auction

For reserve prices $p_1, \dots, p_n \in [0,1]$, the *Ausubel–Cramton–Vickrey (ACV) auction* is the direct mechanism in which each bidder reports a value in $[0,1]$, non-participation being treated as a report of $0$, and, with $i^*(\theta) \in \arg\max_i \theta_i$ under arbitrary tie-breaking:

- the object goes to $i^*(\theta)$ if $\theta_j > p_j$ for some bidder $j$, and is not sold otherwise;
- the winner $i$ pays $\max\{p_i, \max_{j \neq i} \theta_j\}$ if $\theta_j \le p_j$ for every $j \neq i$, and $\max_{j \neq i} \theta_j$ if $\theta_j > p_j$ for some $j \neq i$; losers pay nothing.

The winner pays his threshold price, the lowest report with which he would still win. With all reserves equal to $0$ it is the Vickrey (second-price) auction.

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)

## Proof depends on

None.

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 4.3, Definition 1.
