# The two-phase secretary auction

For $k = 1$ and an integer $1 \le j \le n$, the mechanism $M(j)$ for [online auctions](online-auctions-with-arrivals-departures-and-random-ordering.md) runs as follows. Let $\tau$ be the arrival time of the $j$-th bidder, $p_1$ the highest and $p_2$ the second-highest bid among the bidders arrived by time $\tau$. In the first phase, if an agent bidding at least $p_1$ is still present at $\tau$, sell to such an agent at price $p_2$. Otherwise, in the second phase, sell at price $p_1$ to the first agent who bids at least $p_1$, breaking ties among simultaneous arrivals uniformly at random.

## Depends on

- [Online auctions with arrivals, departures and random ordering](online-auctions-with-arrivals-departures-and-random-ordering.md)

## Proof depends on

None.

## Sources

- Mohammad T. Hajiaghayi, Robert Kleinberg and David C. Parkes, "Adaptive Limited-Supply Online Auctions", Proceedings of the 5th ACM Conference on Electronic Commerce (EC 2004), 71–80, doi:10.1145/988772.988784, Section 5.1, the mechanism $M(j)$ (p. 74).
