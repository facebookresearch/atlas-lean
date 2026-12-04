# The half-sample secretary auction is four-competitive

With distinct values, the mechanism $M(\lfloor n/2 \rfloor)$ is a strategyproof online single-item auction that is $(4 + o(1))$-competitive for both efficiency and revenue, against the offline Vickrey benchmarks $v^{(1)}$ and $v^{(2)}$, under the [random ordering hypothesis](online-auctions-with-arrivals-departures-and-random-ordering.md).

## Proof sketch

If the item sells at $\tau$, the highest bidder among the first half is present; with probability $1/2 - O(1/n)$ it is the overall highest bidder, and then with probability $1/2 - O(1/n)$ the second-highest bidder is also in the first half, so it pays $v^{(2)}$. If the item does not sell at $\tau$, with probability about $1/4$ the highest bidder is in the second half and the second-highest in the first, and the highest bidder then buys at $v^{(2)}$. Whether the item sells at $\tau$ depends only on the order within the first half, which is independent of how the two highest bidders are split between the halves, so in both cases the highest bidder buys at the second-highest price with probability at least $1/4 - O(1/n)$.

## Depends on

- [Online auctions with arrivals, departures and random ordering](online-auctions-with-arrivals-departures-and-random-ordering.md)
- [The two-phase secretary auction](the-two-phase-secretary-auction.md)

## Proof depends on

- [The two-phase secretary auction is strategyproof](the-two-phase-secretary-auction-is-strategyproof.md)

## Sources

- Mohammad T. Hajiaghayi, Robert Kleinberg and David C. Parkes, "Adaptive Limited-Supply Online Auctions", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 71–80, doi:10.1145/988772.988784, Section 5.1, Theorem 5 and its proof (p. 75).
