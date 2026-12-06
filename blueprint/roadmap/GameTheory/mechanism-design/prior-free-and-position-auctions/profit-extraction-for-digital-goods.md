# Profit extraction for digital goods

Fix a real target $R\ge0$ independently of the reports in this finite market. Among $k\in\{1,\ldots,n\}$ with at least $k$ bids weakly above $R/k$, take the **largest** $k$. If none exists, allocate nothing and charge zero. Otherwise sell to every bidder with $b_i\ge R/k$ at price $R/k$; the rest pay zero. There are exactly $k$ buyers: if a further bidder could pay this price, then $k+1$ bidders could pay the weakly lower $R/(k+1)$. Thus ties at the sale price need no rationing. At $R=0$ every bidder receives a free copy; an empty market makes no sale.

This mechanism is dominant-strategy incentive compatible, individually rational and normalized (the payment of a zero bid is zero). For every nonnegative bid vector, its profit is $R$ if $R\le\mathcal F(b)$ and zero otherwise. This is a target in **revenue units**, not a price offered to each buyer.

## Proof sketch

For $R>0$, some size $k$ qualifies exactly when some $k b_{(k)}\ge R$. On success exactly $k$ payments of $R/k$ are collected; the zero-target and no-sale cases have zero revenue.

Fix $i$ and the other bids. Let $K$ be the largest $k\in\{1,\ldots,n\}$ for which at least $k-1$ **other** bidders can pay $R/k$; $k=1$ always qualifies. No size above $K$ is feasible, even with an arbitrarily high bid from $i$. At bid $z\ge R/K$, size $K$ is feasible and $i$ buys at $R/K$. If $z<R/K$, a sale of any size $k\le K$ costs at least $R/K$, so $i$ cannot win. This is binary service at a threshold independent of $i$’s report, including equality.

## Depends on

- [Digital goods auction and single-price benchmarks](digital-goods-auction-and-single-price-benchmarks.md)
- [Dominant-strategy incentive compatibility of a single-parameter auction](../myerson-s-lemma-and-revenue-equivalence/dsic.md)

## Proof depends on

- [Critical-bid mechanisms are truthful and coincide with Myerson payments](../single-parameter-auctions/critical-bid-mechanisms-are-truthful-and-coincide-with-myerson-payments.md)

## Sources

- J. D. Hartline and A. R. Karlin, “Profit Maximization in Mechanism Design”, in *Algorithmic Game Theory*, Cambridge University Press, 2007, §13.4.4, Definitions 13.39–13.40, p. 347, and Exercise 13.10, p. 361.
