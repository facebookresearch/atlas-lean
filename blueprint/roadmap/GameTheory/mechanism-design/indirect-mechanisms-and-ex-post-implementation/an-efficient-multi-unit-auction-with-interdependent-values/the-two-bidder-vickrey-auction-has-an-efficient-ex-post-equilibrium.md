# The two-bidder Vickrey auction has an efficient ex post equilibrium

Under A.1, A.2 and A.3+, in the [Vickrey auction](the-vickrey-multi-unit-auction.md) with two bidders and $K$ units, let $\beta$ and $\gamma$ solve (the first argument of each $v$ being bidder 1's signal)

$$
v_{1k}(s_1, \beta) = v_{2,K-k+1}(s_1, \beta), \qquad v_{2k}(\gamma, s_2) = v_{1,K-k+1}(\gamma, s_2),
$$

and let bidder 1 bid $\hat b_{1k}(s_1) = v_{1k}(s_1, \beta)$ and bidder 2 bid $\hat b_{2k}(s_2) = v_{2k}(\gamma, s_2)$ for a $k$-th unit. These bids are nonincreasing in $k$ and form an efficient ex post equilibrium.

## Proof sketch

With two bidders the Vickrey auction splits into $K$ single-unit second-price auctions, bidder 1's $k$-th bid against bidder 2's $(K - k + 1)$-th. Each bid is Maskin's two-bidder second-price bid, which satisfies $\hat b_{ik}(s_i) \ge \hat b_{j,K-k+1}(s_j)$ exactly when

$$
\hat b_{ik}(s_i) \ge v_{ik}(s) \ge v_{j,K-k+1}(s) \ge \hat b_{j,K-k+1}(s_j).
$$

Hence bids rank marginal values, the allocation is efficient, every won unit has nonnegative surplus, and no unwon unit could be bought at a price below its value.

## Depends on

- [Multi-unit auctions with interdependent downward-sloping values](multi-unit-auctions-with-interdependent-downward-sloping-values.md)
- [The Vickrey multi-unit auction](the-vickrey-multi-unit-auction.md)

## Proof depends on

None.

## Sources

- Motty Perry and Philip J. Reny, "An Efficient Auction", Econometrica 70(3) (2002), 1199–1212, doi:10.1111/1468-0262.00322, Section 3, equation (3.2) and Proposition 3.1 with its proof (pp. 1203–1205).
