# The two-phase secretary auction is strategyproof

For every $1 \le j \le n$, [the mechanism $M(j)$](the-two-phase-secretary-auction.md) is strategyproof.

## Proof sketch

Agent $i$ faces the price schedule that is infinite until $j - 1$ outside bids have arrived, then equals the highest outside bid among the first $j - 1$, then the highest outside bid among the first $j$ once $j$ outside bids have arrived, until an outside bid at least that high is present, and infinite afterwards; this schedule does not depend on $i$'s report and $M(j)$ sells to $i$ exactly as in [the delayed-sale criterion](delayed-sales-at-agent-independent-minimum-prices-are-strategyproof.md). Ties in the second phase are handled by random priorities built into the schedules.

## Depends on

- [The two-phase secretary auction](the-two-phase-secretary-auction.md)

## Proof depends on

- [Delayed sales at agent-independent minimum prices are strategyproof](delayed-sales-at-agent-independent-minimum-prices-are-strategyproof.md)

## Sources

- Mohammad T. Hajiaghayi, Robert Kleinberg and David C. Parkes, "Adaptive Limited-Supply Online Auctions", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 71–80, doi:10.1145/988772.988784, Section 5.1, Lemma 4 and its proof (pp. 74–75).
