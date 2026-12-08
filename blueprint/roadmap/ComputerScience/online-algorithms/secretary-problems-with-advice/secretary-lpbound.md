# LP constraint bound of the classical secretary problem

The `i`-th candidate
(1-based) is the best so far with probability `1 / i`, independently of the earlier relative
ranks, and can be accepted only if the policy has not stopped before, giving
`x i ≤ (1 / i) * (1 - ∑_{j < i} x j)`.
