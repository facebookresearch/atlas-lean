# The Vickrey-payoff truncation is a best reply

Let $(f, P)$ be a [core-selecting](core-selecting-package-auctions-and-truncation-reports.md) direct auction mechanism that favors bidder $j$ in ties, fix the other bidders' reports, and let $\bar\pi_j$ be bidder $j$'s Vickrey payoff at its true value $u_j$ against those reports. Then the $\bar\pi_j$ truncation of $u_j$ is a best reply for bidder $j$ and earns exactly $\bar\pi_j$, and this remains a best reply when bidder $j$ may also use shills.

## Proof sketch

Any report earning more than $\bar\pi_j$ would leave the other bidders less than $w(N - j)$, so $N - j$ would block, contradicting core selection; shills do not help, by [the shill characterization](core-selection-is-equivalent-to-shill-proof-vickrey-payoff-bounds.md). The truncation report raises the reported total value of $j$-winning assignments to $w(N - j)$ exactly, so with $j$ favored it wins, and individual rationality for reported values gives at least $\bar\pi_j$ in true values.

## Depends on

- [Core-selecting package auctions and truncation reports](core-selecting-package-auctions-and-truncation-reports.md)

## Proof depends on

- [Core selection is equivalent to shill-proof Vickrey payoff bounds](core-selection-is-equivalent-to-shill-proof-vickrey-payoff-bounds.md)

## Sources

- Robert Day and Paul Milgrom, "Core-selecting package auctions", International Journal of Game Theory 36(3–4) (2008), 393–407, doi:10.1007/s00182-007-0100-7, Section 4, Theorem 2 and its proof (pp. 401–402).
