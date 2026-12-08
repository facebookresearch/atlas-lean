# Bidder-optimal core payoffs are equilibria of every core-selecting auction

For every value profile $u$ and every bidder-optimal core imputation $\pi$ in [the package auction model](core-selecting-package-auctions-and-truncation-reports.md), the profile in which each bidder $j$ reports the $\pi_j$ truncation of $u_j$ is a full-information Nash equilibrium of every core-selecting auction (with suitable tie-breaking). In it the assignment maximizes true total value and the payoff vector is $\pi$, including $\pi_0$ for the seller.

## Proof sketch

No assignment has reported value above $\pi_0$, since a smallest coalition exceeding it would block $\pi$. Bidder optimality gives, for each $j$, a coalition containing the seller but not $j$ that is exactly satisfied at $\pi$, so the reported value of $N - j$ is at least $\pi_0$; by [the truncation best-reply theorem](the-vickrey-payoff-truncation-is-a-best-reply.md), $j$ can earn at most $\pi_j$. With ties broken toward the truly efficient assignment, the reports yield exactly $\pi$.

## Depends on

- [Core-selecting package auctions and truncation reports](core-selecting-package-auctions-and-truncation-reports.md)

## Proof depends on

- [The Vickrey-payoff truncation is a best reply](the-vickrey-payoff-truncation-is-a-best-reply.md)

## Sources

- Robert Day and Paul Milgrom, "Core-selecting package auctions", International Journal of Game Theory 36(3–4) (2008), 393–407, doi:10.1007/s00182-007-0100-7, Section 4, Theorem 3 and its proof (pp. 402–403).
