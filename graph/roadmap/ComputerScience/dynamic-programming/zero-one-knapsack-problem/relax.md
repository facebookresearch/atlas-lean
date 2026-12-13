# Profit-indexed knapsack transition

For an item with profit $p_k$ and weight $w_k$ and the
previous row $A$, the new entry at profit $p$ is the minimum of $A(p)$ (skip the item) and, when
$p_k \le p$, $A(p - p_k) + w_k$ (take it). `none` marks an unreachable profit, so the minimum is
`Option.merge min`, for which `none` is neutral.
