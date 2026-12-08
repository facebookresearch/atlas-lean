# The 1/e-sample secretary auction is e-competitive for efficiency

With distinct values, the mechanism [$M(\lfloor n/e \rfloor)$](the-two-phase-secretary-auction.md) is a strategyproof online single-item auction that is $(e + o(1))$-competitive for efficiency and $(e^2 + o(1))$-competitive for revenue against the offline Vickrey benchmarks, under the random ordering hypothesis.

## Proof sketch

If the item sells at $\tau$, the buyer is the overall highest bidder with probability $\lfloor n/e \rfloor / n$; otherwise the second phase is the classical secretary rule with a sample of size about $n/e$, which selects the highest bidder with probability $1/e - o(1)$. For revenue, the highest bidder buys at the second-highest price in the first phase with probability $(1/e)^2 - O(1/n)$.

## Depends on

- [Online auctions with arrivals, departures and random ordering](online-auctions-with-arrivals-departures-and-random-ordering.md)
- [The two-phase secretary auction](the-two-phase-secretary-auction.md)

## Proof depends on

- [The two-phase secretary auction is strategyproof](the-two-phase-secretary-auction-is-strategyproof.md)
- [The finite `1/e` bound for the floor cutoff](../../../../ComputerScience/online-algorithms/prophet-and-secretary-stopping-rules/floor-div-exp-one-threshold-bound.md)

## Sources

- Mohammad T. Hajiaghayi, Robert Kleinberg and David C. Parkes, "Adaptive Limited-Supply Online Auctions", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 71–80, doi:10.1145/988772.988784, Section 5.1, Theorem 8 and its proof (p. 75).
