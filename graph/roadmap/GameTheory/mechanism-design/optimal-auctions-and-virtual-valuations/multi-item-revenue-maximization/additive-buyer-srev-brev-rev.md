# Separate-selling revenue SREV of an additive buyer with independent item values

A seller has $n$ heterogeneous items and faces one buyer whose value for item $j$ is $v_j \ge 0$, drawn independently from distributions $D_1, \dots, D_n$; the buyer's value for a set $S$ is $\sum_{j \in S} v_j$. The revenue of selling the items separately at the best posted prices is $\mathrm{SREV}(D) = \sum_j \sup_{p \ge 0} p \Pr[v_j \ge p]$, the sum over the items of the [monopoly revenue](../monopoly-revenue.md) of each value distribution. It is compared with the [optimal revenue](../optimal-revenue-2.md) $\mathrm{REV}(D)$ of truthful, individually rational mechanisms and with the [grand-bundle revenue](../bundle-revenue.md) $\mathrm{BREV}(D)$ of selling all items together at the best price. Suprema are needed because an optimal price need not exist: for a value with $\Pr[v_j \ge p] = 1/(1 + p)$ the revenue $p/(1 + p)$ of every price $p$ is below its supremum $1$.

## Sources

- M. Babaioff, N. Immorlica, B. Lucier, S. M. Weinberg, "A Simple and Approximately Optimal Mechanism for an Additive Buyer", FOCS 2014; Journal of the ACM 67(4) (2020), arXiv:1405.6146.
- S. Hart, N. Nisan, "Approximate revenue maximization with multiple items", Journal of Economic Theory 172 (2017); EC 2012.
