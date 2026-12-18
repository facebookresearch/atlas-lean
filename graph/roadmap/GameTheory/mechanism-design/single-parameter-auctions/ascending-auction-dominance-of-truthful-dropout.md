# Ascending auction dominance of truthful dropout

**Theorem.** In the ascending (English button) auction with private values, let bidder $i$ have value $v_i$. The strategy of remaining active while the price is below $v_i$ and dropping out when the price reaches $v_i$ weakly dominates every other strategy of bidder $i$: against every strategy profile of the other bidders, it yields bidder $i$ a payoff at least as high as any other strategy. Consequently, when every bidder uses this strategy, a bidder with the highest value wins and the transaction price is the second-highest value $V_{(n-1:n)}$.

## Depends on

- [Standard auction econometric model](../../../Economics/econometric-theory/structural-auction-identification/standard-auction-econometric-model.md)

## Proof depends on

None.

## Expansion

- **Reduction to a stopping price.** Fix the rivals' strategies and a realization of their private information. Along any history, the rivals' dropout behavior determines the price $p^{\ast}$ at which the last rival would drop out if $i$ stayed in, and $i$'s own strategy determines a price at which $i$ drops out; the price path up to either event does not depend on $i$'s planned dropout price.
- **Comparison.** If $p^{\ast} \lt v_i$, truthful dropout wins at price $p^{\ast}$ with payoff $v_i - p^{\ast} \gt 0$, while any other strategy either also wins at $p^{\ast}$ or drops out first and gets $0$. If $p^{\ast} \ge v_i$, truthful dropout gets $0$, while any other strategy that wins pays $p^{\ast} \ge v_i$ and gets at most $0$.
- **Outcome.** When all bidders drop out at their values, the last remaining bidder has the highest value, and the price stops when the bidder with the second-highest value drops out.

## Sources

- William Vickrey, "Counterspeculation, Auctions, and Competitive Sealed Tenders", *The Journal of Finance* 16(1):8–37, 1961, [doi:10.1111/j.1540-6261.1961.tb02789.x](https://doi.org/10.1111/j.1540-6261.1961.tb02789.x).
- Paul R. Milgrom and Robert J. Weber, "A Theory of Auctions and Competitive Bidding", *Econometrica* 50(5):1089–1122, 1982, [doi:10.2307/1911865](https://doi.org/10.2307/1911865).
