# Orthogonal Perturbation Lower Tail

For some absolute constants `c, C > 0`, the probability that the least singular value of
`diagonal d + U` is at most `t` is bounded by `t ^ c * (K * n / δ) ^ C`. Here `n ≥ 2`,
`U` is sampled from a measure `μ` on the full real orthogonal group with
`μ.IsHaarMeasure` and `IsProbabilityMeasure μ`, and its entries are cast to `ℂ`.
The bound holds for `t > 0`, `1 ≤ K`, `0 < δ < 1`, and `d : Fin n → ℂ` such that
each `‖d i‖ ≤ K` and some `i, j` satisfy `δ ≤ ‖d i ^ 2 - d j ^ 2‖`. The least
singular value is the zero-indexed singular value at `n - 1`.
