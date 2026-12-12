# Feasible intercept raise at a specified positive-intercept kink

Let `rr : Fin N → ℝ →
ℝ` be curves concave and continuous on `[0, 1]` with `rr i 0 ≥ 0`, and write `F(p) = ∫ v,
anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i))`. Suppose buyer `k` has `0 < a < 1`
with `rr k` monotone on `[0, a]`, `rr k q = rr k a * (1 - q) / (1 - a)` on `[a, 1]`, and `rr k 0
< rr k a`; is affine `rr k q = b + m * q` on `[0, Q]` for `Q ∈ (0, 1)` and `b > 0`; satisfies `β
* Q = b + m * Q` for `β > 1`; and has a kink `rightSlope (rr k) Q < m`. If `F ≤ 1` on `(1, ∞)`,
`F(β) = 1`, `HasDerivWithinAt F d (Ioi β) β` with `d < 0`, `F < 1` on `(β, ∞)`, and `∑ i, rr i 0
< 1`, then there exists `c > rr k 0` such that replacing `rr k` with `interceptHull (rr k) c`
preserves `F ≤ 1` on `(1, ∞)` and preserves concavity, continuity, nonnegative intercept, and
monotonicity on `[0, a]` and the same linear-tail formula on `[a, 1]` for the raised curve.

Inspired by Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of
Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1,
second bullet. The finite-price sufficient condition for a specified buyer with positive
intercept is derived here; it does not cover the zero-intercept case or assert preservation of
optimal-auction revenue.
