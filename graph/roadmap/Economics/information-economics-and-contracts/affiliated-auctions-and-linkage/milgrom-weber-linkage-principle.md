# Milgrom–Weber Linkage Principle and Auction Revenue Ranking

In the symmetric model with affiliated signals, suppose that there are $n\ge 2$ risk-neutral bidders and that the joint density $f$ of $(S,X_1,\dots,X_n)$ is symmetric in the signals, affiliated, and positive and continuous on its exact support, a product of bounded intervals; in item 3 the same is assumed of the joint density of $(S,X_0,X_1,\dots,X_n)$. Let $Y_1=\max_{j\ne 1}X_j$ and $v(x,y)=\mathbb{E}\bigl[V_1\mid X_1=x,\ Y_1=y\bigr]$, and suppose that $v(x,y)$ is strictly increasing in $x$. Then the following hold.

1. (Equilibria.) The first-price, second-price and English auctions have symmetric equilibria in nondecreasing bidding strategies. In the second-price auction the symmetric equilibrium strategy is

    $$
    b(x)=v(x,x)=\mathbb{E}\bigl[V_1\mid X_1=x,\ Y_1=x\bigr].
    $$

2. (Revenue ranking.) In these equilibria the expected selling price of the English auction is at least that of the second-price auction, which is at least that of the first-price auction. The Dutch auction is strategically equivalent to the first-price auction and yields the same expected price.

3. (Linkage and revelation.) If the seller holds a signal $X_0$ such that $(S,X_0,X_1,\dots,X_n)$ is affiliated, then a policy of publicly announcing $X_0$ does not lower the expected selling price in the first-price, second-price or English auction. Among measurable revelation policies $\varphi(X_0)$, full and honest revelation of $X_0$ maximizes the expected price in each of these formats.

The common mechanism is linkage: the more closely the price paid by the winner is tied, through affiliation, to information beyond the winner's own signal, the higher the expected price.

## Depends on

- [Affiliated Signals Auction Model](affiliated-signals-auction-model.md)

## Proof depends on

- [Affiliated Signals Auction Model](affiliated-signals-auction-model.md)

## Expansion

A proof must establish the basic properties of affiliation (preservation under nondecreasing functions and under marginalization, and monotonicity of conditional expectations of nondecreasing functions), use them to verify the equilibrium strategies in each format, including the differential equation characterizing the first-price strategy, and compare expected prices by showing that a format in which the winner's payment depends more strongly on affiliated information yields a higher expected price, together with the application of this comparison to the release of $X_0$.

## Sources

- Paul R. Milgrom and Robert J. Weber, "A Theory of Auctions and Competitive Bidding", *Econometrica* 50(5):1089–1122, 1982, [doi:10.2307/1911865](https://doi.org/10.2307/1911865).
