# The two-round auction with pairwise bids

The *two-round auction*, in the setting of [multi-unit auctions with interdependent values](multi-unit-auctions-with-interdependent-downward-sloping-values.md), runs as follows. In round 1 each bidder submits, against every other bidder, a bid for each of the $K$ units. If at most two bidders submit bids, their bids against each other are used as in the [Vickrey auction](the-vickrey-multi-unit-auction.md) and the auction ends. Otherwise all bids are revealed, and in round 2 each bidder $i$ submits bids $b_{ik}^{jl}$ for all $j \ne i$ and all $k, l$ with $k + l \le K + 1$, its bid against $j$ when its $k$-th and $j$'s $l$-th unit are at stake.

Units are allocated one at a time: with $k_j - 1$ units so far allocated to each bidder $j$, bidder $i$ receives the next unit if $b_{ik_i}^{jk_j} \ge b_{jk_j}^{ik_i}$ for all $j \ne i$. A bidder allocated $k > 0$ units pays $p_{i1} + \dots + p_{ik}$, where $p_{ik}$ is the $(K - k + 1)$-st largest bid, counting repetitions, among $\{ b_{jl}^{ik} : j \ne i, \ 1 \le l \le K - k + 1 \}$.

## Depends on

- [Multi-unit auctions with interdependent downward-sloping values](multi-unit-auctions-with-interdependent-downward-sloping-values.md)
- [The Vickrey multi-unit auction](the-vickrey-multi-unit-auction.md)

## Proof depends on

None.

## Sources

- Motty Perry and Philip J. Reny, "An Efficient Auction", Econometrica 70(3) (2002), 1199–1212, doi:10.1111/1468-0262.00322, Section 4, the auction rules (pp. 1205–1206).
