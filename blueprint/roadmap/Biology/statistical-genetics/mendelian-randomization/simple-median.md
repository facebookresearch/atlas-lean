# Simple Median

The simple median of `x : Fin J → ℝ`, via the order statistics `x ∘ Tuple.sort x`:
`x (sort x ⟨J / 2⟩)` (the `(k+1)`-st order statistic) when `J = 2 * k + 1` is odd, and
`(x (sort x ⟨J / 2 - 1⟩) + x (sort x ⟨J / 2⟩)) / 2` (the mean of the `k`-th and `(k+1)`-st
order statistics) when `J = 2 * k` is even. It is the junk value `0` for `J = 0`; the
consistency theorem assumes `0 < J`.
