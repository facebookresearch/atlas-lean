# Truthful bidding in an Ausubel–Cramton–Vickrey auction survives any resale

In the ACV auction with any reserve prices $p_1,\dots,p_n$, for every resale procedure satisfying feasibility and individual rationality, participating and reporting one's true value is an ex post equilibrium, after which no resale occurs: for all values $\theta$ and every deviation $\hat\theta_i \in [0,1] \cup \{\varnothing\}$ of any bidder $i$,

$$\theta_i\,\chi_i(\theta) - \psi_i(\theta) \ge v_i\big(\chi(\hat\theta_i, \theta_{-i}); \theta\big) - \psi_i(\hat\theta_i, \theta_{-i}).$$

## Proof sketch

Compare bidder $i$'s truthful payoff with any deviation, case by case (the source's Appendix C), using only that resale payoffs are individually rational and do not exceed the surplus $\max_k \theta_k$ when the object is allocated. If $i$ wins under truth-telling: a deviation that still wins pays the same price; one that makes another bidder $j$ win is possible only if $\theta_j = \max_{k \ne i}\theta_k$ equals $i$'s threshold price, and then $i$'s resale payoff is at most $\theta_i - \theta_j$, his truthful payoff; one that leaves the object unsold allows no resale. If another bidder $j$ wins under truth-telling: a deviation that does not win leaves $j$ winning or the object unsold, so no resale occurs; a deviation that wins pays at least $\theta_j = \max_k \theta_k$ (exactly $\max\{p_i, \theta_j\}$ when no other bidder reports above his reserve), which is at least $i$'s resale payoff. If the object is unsold under truth-telling: a deviation that keeps it unsold allows no resale; one that makes another bidder $j$ win means $\theta_j \ge \hat\theta_i > p_i \ge \theta_i$ and $\theta_j \ge \theta_k$ for all $k \ne i$, so the allocation to $j$ is efficient for the true values and no resale gain arises; and one that makes $i$ win costs $\max\{p_i, \max_{j \ne i}\theta_j\}$, which is at least his resale payoff $\max_j \theta_j$ because $\theta_i \le p_i$.

## Depends on

- [Ausubel–Cramton–Vickrey auction](ausubel-cramton-vickrey-auction.md)
- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)

## Proof depends on

None.

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 4.3, Theorem 2, proved as Theorem 4 in Appendix C, and footnote 16.
