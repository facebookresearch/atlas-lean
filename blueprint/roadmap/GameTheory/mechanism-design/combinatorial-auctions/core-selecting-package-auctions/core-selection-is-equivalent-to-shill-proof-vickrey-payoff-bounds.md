# Core selection is equivalent to shill-proof Vickrey payoff bounds

An efficient direct auction mechanism, in the sense of [core-selecting package auctions](core-selecting-package-auctions-and-truncation-reports.md), has the property that no bidder can ever earn more than its Vickrey payoff by splitting into several bidders (shills) if and only if it is core-selecting.

## Proof sketch

A coalition $S$ of shills without the seller could instead merge and earn its joint Vickrey payoff $w(N) - w(N - S)$. Requiring $\sum_{j \in S} \pi_j \le w(N) - w(N - S)$ for all such $S$ is, by efficiency, the same as $\sum_{j \in T} \pi_j \ge w(T)$ for every coalition $T$ containing the seller, and coalitions without the seller have value $0$; this is exactly the core.

## Depends on

- [Core-selecting package auctions and truncation reports](core-selecting-package-auctions-and-truncation-reports.md)

## Proof depends on

None.

## Sources

- Robert Day and Paul Milgrom, "Core-selecting package auctions", International Journal of Game Theory 36(3–4) (2008), 393–407, doi:10.1007/s00182-007-0100-7, Section 3, Theorem 1 and its proof (p. 399).
