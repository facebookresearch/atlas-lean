# AdWords instance data

An AdWords instance has $q$ queries and $m$ bidders, the queries indexed from zero by $t \in \{0, \dots, q - 1\}$ and the bidders by $j \in \{0, \dots, m - 1\}$; either count may be zero. It records each bidder's initial budget, a real number $B_j > 0$, and each query–bidder pair's bid, a real number $b_{tj} \ge 0$. Bids need not fit the initial budgets ($b_{tj} > B_j$ is allowed), and zero bids are allowed. Query indices represent arrival order.

## Remarks

Other pages state the rest of the AdWords problem and its LP relaxation:

- the truncated-spend and all-or-nothing spending modes: [AdWords spending conventions](spend-mode.md);
- the remaining budgets, the revenue and the assignments of a run: [State of a finite AdWords run](ledger.md);
- the settlement of one query, with its payment: [Settle one query](step.md);
- the online, irrevocable assignment of the queries in arrival order and the total revenue: [Run a deterministic AdWords policy](run.md);
- the offline fractional relaxation: [The AdWords primal as an inequality-form linear program](lp-relaxation/primal-lp.md), [Feasible fractions in the AdWords primal LP](lp-relaxation/primal-feasible.md) and [Primal AdWords objective](lp-relaxation/primal-objective.md);
- its dual: [Feasible prices in the AdWords dual LP](lp-relaxation/dual-feasible.md) and [Dual AdWords objective](lp-relaxation/dual-objective.md);
- [weak duality](lp-relaxation/primal-objective-le-dual-objective.md) and [complementary slackness](lp-relaxation/primal-objective-eq-dual-objective-iff.md);
- the bid ratio: [Bid-to-budget ratio](bid-ratio.md) and [Least nonnegative uniform bid bound](bid-ratio-le-iff.md).

## Sources

- A. Mehta, A. Saberi, U. Vazirani and V. Vazirani, "AdWords and Generalized Online Matching", Journal of the ACM 54(5), 2007, §§1, 1.1 and 6, for the budgeted input model.
