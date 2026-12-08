# The two-round auction has an efficient ex post equilibrium

Under A.1–A.3 with $N \ge 3$ bidders, the following is an efficient ex post equilibrium of [the two-round auction](the-two-round-auction-with-pairwise-bids.md): in round 1, bidder $i$ bids $\hat b_{ik}^{j,K-k+1}(s_i, 0)$ against each $j$ for each unit $k$, computed with the signals of the bidders other than $i$ and $j$ set to $0$; in round 2, with $\tilde s$ the signals inferred from the round-1 bids, it bids $\hat b_{ik}^{jl}(s_i, \tilde s_{-ij})$ for all $j \ne i$ and $k + l \le K + 1$, using the [pairwise second-price bids](pairwise-second-price-bids-order-marginal-values.md). With two bidders the same holds under A.3+, where the auction is [the two-bidder Vickrey auction](the-two-bidder-vickrey-auction-has-an-efficient-ex-post-equilibrium.md).

## Proof sketch

Round-1 bids are strictly increasing in the bidder's own signal, so the true signals are inferred, and in round 2 every pair of bids is the pairwise second-price bid with the other signals known. By [the ordering lemma](pairwise-second-price-bids-order-marginal-values.md) the allocation rule always gives the next unit to a bidder with the highest remaining marginal value, so the outcome is efficient. A bidder's payment for a $k$-th unit is a bid of the others that does not depend on its own strategy, and the lemma shows it is at most the unit's value when the unit is won and at least the value when it is not. Round-1 deviations cannot change the others' round-2 bids against the deviator, and abstaining forfeits nonnegative surplus.

## Depends on

- [The two-round auction with pairwise bids](the-two-round-auction-with-pairwise-bids.md)
- [Pairwise second-price bids order marginal values](pairwise-second-price-bids-order-marginal-values.md)

## Proof depends on

- [Pairwise second-price bids order marginal values](pairwise-second-price-bids-order-marginal-values.md)
- [The two-bidder Vickrey auction has an efficient ex post equilibrium](the-two-bidder-vickrey-auction-has-an-efficient-ex-post-equilibrium.md)

## Sources

- Motty Perry and Philip J. Reny, "An Efficient Auction", Econometrica 70(3) (2002), 1199–1212, doi:10.1111/1468-0262.00322, Section 4, Theorem 4.1, and the Appendix, proof of Theorem 4.1 (pp. 1207, 1210–1212).
