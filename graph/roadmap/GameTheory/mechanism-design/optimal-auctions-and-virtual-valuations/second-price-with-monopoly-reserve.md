# Second price with the monopoly reserve is optimal

In the [regular single-parameter auction model](regular-auction-model.md), suppose the $n \ge 1$
bidders' values are independent draws from the same distribution on $[a,b]$, with
$0 \le a < b$ and common nondecreasing virtual valuation $\phi$. There is one item:
feasible allocations are nonnegative vectors of winning probabilities whose sum is at most one.

Use the [monopoly reserve](monopoly-reserve.md)

$$
r = \inf\{t \in [a,b] : \phi(t) \ge 0\}.
$$

When $\phi$ has a whole interval of zeros, $r$ is the leftmost zero. If $\phi(a) \ge 0$,
then $r=a$. The convention for an empty set is never to sell; here that case cannot
occur since $\phi(b)=b>0$.

If the highest bid is below $r$, nobody wins or pays. Otherwise the highest bidder wins,
with ties going to the least index. The winner pays the larger of $r$ and the highest other
bid, or just $r$ if there is only one bidder. All other payments are zero.

This auction is dominant-strategy incentive compatible and individually rational, and
maximizes expected revenue among all feasible mechanisms with these properties. Optimality
concerns expected revenue, not uniqueness of the winner rule when virtual values tie.

## Depends on

- [Regular single-parameter auction model](regular-auction-model.md)
- [Single-item feasible allocations](feasible-set.md)
- [Monopoly reserve](monopoly-reserve.md)
- [Allocation of the second-price auction with reserve](reserve-allocation.md)
- [Payments of the second-price auction with reserve](reserve-payment.md)

## Proof depends on

- [Virtual surplus maximization is revenue optimal](optimality-of-virtual-surplus-maximization.md)
- [Virtual value at the upper endpoint](virtual-value-right.md)
- [Nonnegative virtual value implies that the reserve is met](monopoly-reserve-le-of-virtual-value-non.md)
- [Virtual value is nonnegative at and above the reserve](virtual-value-nonneg-of-monopoly-reserve.md)
- [Integral of a monotone step](integral-step-eq.md)

## Related topics

- [Optimality of the strict-reserve auction](is-greatest-reserve-revenue-icc.md): this version requires a bid strictly above the cutoff and compares revenue with Bayesian incentive-compatible mechanisms satisfying interim IR.

## Sources

- Source: [Roger B. Myerson, *Optimal Auction Design*, Mathematics of Operations Research 6 (1981) (§5)][myerson1981optimal] (not read; unverified)
- Source: [Tim Roughgarden, *Revenue-Maximizing Auctions*, Stanford University, CS364A Lecture 5 (2013) (§3.1)][roughgarden2013revenue]

[myerson1981optimal]: https://doi.org/10.1287/moor.6.1.58
[roughgarden2013revenue]: http://theory.stanford.edu/~tim/f13/l/l5.pdf
