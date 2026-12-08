# Vickrey with lazy reserves solves the relaxed problem but invites non-local deviations

In the model of [auctions with unknown resale](auctions-with-unknown-resale-and-the-robust-revenue-problem.md), suppose each bidder's [virtual valuation](../virtual-value.md) $\nu_i$ is negative below a point $r_i$ and positive above it. The *Vickrey auction with lazy reserves* gives the object to the highest bidder $i^*$ if $\theta_{i^*} > r_{i^*}$, charging him $\max\{r_{i^*}, \theta_{(2)}\}$, and otherwise keeps it; losers pay nothing.

1. Its allocation maximizes expected virtual surplus under the Bertrand resale procedure, the objective of the relaxed problem that keeps only local incentive constraints.
2. With two bidders and $r_1 > r_2$, it is not incentive compatible under Bertrand resale: a type $\theta_1 \in (r_2, r_1)$ of bidder 1 gains by reporting any $\hat\theta_1 < \theta_1$.

So an optimal auction must account for non-local deviations in which a bidder underbids to lose and then buys the object in resale.

## Proof sketch

1. As in the proof for a common zero of the virtual valuations, at a profile without ties with highest bidder $i^*$ the virtual surplus under Bertrand resale of allocating to $j$ is at most that of allocating to $i^*$, which is $\nu_{i^*}(\theta_{i^*})$; so the pointwise maximum is to sell to $i^*$ exactly when $\nu_{i^*}(\theta_{i^*}) > 0$, that is, when $\theta_{i^*} > r_{i^*}$.
2. Fix $\theta_1 \in (r_2, r_1)$ and $\hat\theta_1 < \theta_1$. If $\theta_2 > \theta_1$, bidder 2 wins under both reports, and Bertrand resale gives bidder 1 nothing, as his value is not the highest. If $\theta_2 < \max\{\hat\theta_1, r_2\}$, the object stays unsold under both reports, since neither bidder beats his reserve while being highest. If $\theta_2 \in (\max\{\hat\theta_1, r_2\}, \theta_1)$, truthful reporting leaves the object unsold, since bidder 1 is highest but below $r_1$, while the low report makes bidder 2 the highest bidder above his reserve, so bidder 2 wins and bidder 1 buys from him at $\theta_2$, gaining $\theta_1 - \theta_2 > 0$ and paying nothing in the auction. This event has positive probability, so the deviation is profitable.

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)
- [Virtual valuation](../virtual-value.md)

## Proof depends on

- [A common zero of virtual values makes Vickrey with that reserve robustly optimal](a-common-zero-of-virtual-values-makes-vickrey-with-that-reserve-robustly-optimal.md)

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 4.2, the solution of the relaxed problem, Figure 1 and the two-bidder deviation (pp. 9–10).
