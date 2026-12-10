# A zero-intercept seller with a kink admits a feasible intercept raise

Let independent
buyers have value laws `valueLaw (rr i)` for curves concave and continuous on `[0, 1]` with `rr
i 0 ≥ 0`, expected anonymous receipt `F ≤ 1` on `(1, ∞)`, `F(β) = 1` at `β > 1`, `F < 1` on `(β,
∞)`, and `∑ i, rr i 0 < 1`. Suppose buyer `k` has `0 < a < 1`, is monotone on `[0, a]`, linear
`(rr k a) * (1 - q) / (1 - a)` on `[a, 1]`, `rr k 0 < rr k a`, `0 < Q < 1`, `sellQuantile (rr k)
β = Q`, `rr k q = β * q` on `[0, Q]`, and kink `rightSlope (rr k) Q < β`. Then some `c > rr k 0`
gives an intercept hull `interceptHull (rr k) c` preserving `F ≤ 1` on `(1, ∞)`, concavity,
continuity, nonnegative intercept, monotonicity on `[0, a]`, and the same linear-tail formula on
`[a, 1]`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.2 (Analysis I).
