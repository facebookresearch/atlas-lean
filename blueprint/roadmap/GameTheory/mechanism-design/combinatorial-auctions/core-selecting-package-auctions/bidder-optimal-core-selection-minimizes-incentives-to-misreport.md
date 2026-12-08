# Bidder-optimal core selection minimizes incentives to misreport

For a [core-selecting auction](core-selecting-package-auctions-and-truncation-reports.md) $P$, let $\varepsilon_j^P(u)$ be bidder $j$'s maximum gain from deviating from truthful reporting when $j$ is favored, that is, when ties among goods assignments that maximize total reported value are broken by choosing one at which $j$ is a winner whenever one exists. Call $P$ suboptimal at $u$ if some core-selecting auction $\hat P$ has $\varepsilon_j^{\hat P}(u) \le \varepsilon_j^P(u)$ for all $j$, strictly for some. Then a core-selecting auction is never suboptimal if and only if, for every $u$, it chooses a bidder-optimal allocation. Consequently, when the Vickrey outcome is in the core, truthful reporting is an ex post equilibrium of every mechanism that always selects bidder-optimal core allocations.

## Proof sketch

By [the truncation best-reply theorem](the-vickrey-payoff-truncation-is-a-best-reply.md) the largest payoff bidder $j$ can get by deviating is its Vickrey payoff $\bar\pi_j$, so its gain is $\bar\pi_j - \pi_j$; lowering every bidder's gain means raising every bidder's payoff within the core, which is possible exactly when the chosen imputation is not bidder optimal. When the Vickrey outcome is in the core it is the unique bidder-optimal point, so truthful reports already earn $\bar\pi_j$.

## Depends on

- [Core-selecting package auctions and truncation reports](core-selecting-package-auctions-and-truncation-reports.md)

## Proof depends on

- [The Vickrey-payoff truncation is a best reply](the-vickrey-payoff-truncation-is-a-best-reply.md)

## Sources

- Robert Day and Paul Milgrom, "Core-selecting package auctions", International Journal of Game Theory 36(3–4) (2008), 393–407, doi:10.1007/s00182-007-0100-7, Section 5, Theorem 4 and Corollary (pp. 403–404).
