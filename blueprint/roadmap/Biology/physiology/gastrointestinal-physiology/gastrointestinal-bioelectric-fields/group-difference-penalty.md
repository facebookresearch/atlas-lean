# Group Difference Penalty

The group-sparsity penalty of temporal differences, one group per weight across all times:
$\sum_k \big(\sum_t d_k(t)^2\big)^{1/2}$, where $d$ is the temporal difference
(`temporalDifference`: $d_k(0) = W_{k,0}$ and $d_k(t) = W_{k,t} - W_{k,t-1}$ for $t \ge 1$).
