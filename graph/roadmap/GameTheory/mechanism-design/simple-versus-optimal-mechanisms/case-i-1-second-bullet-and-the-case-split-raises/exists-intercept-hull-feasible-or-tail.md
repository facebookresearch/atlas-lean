# A feasible intercept raise or a left-CDF tail for one buyer

Let `rr : Fin N → ℝ → ℝ` be
curves concave and continuous on `[0, 1]` with `rr i 0 ≥ 0`, and write `F(p) = ∫ v,
anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i))`. Suppose buyer `k` has `0 < a < 1`
with `rr k` monotone on `[0, a]`, `rr k q = rr k a * (1 - q) / (1 - a)` on `[a, 1]`, and `rr k 0
< rr k a`, and sells at `β > 1` (`0 < sellQuantile (rr k) β`). If `F ≤ 1` on `(1, ∞)`, `F < 1`
on `(β, ∞)`, and `∑ i, rr i 0 < 1`, then either there exists `c > rr k 0` whose intercept hull
`interceptHull (rr k) c` preserves `F ≤ 1` on `(1, ∞)`, concavity, continuity, nonnegative
intercept, monotonicity on `[0, a]`, and the same linear-tail formula on `[a, 1]`, or there
exists `m : ℝ` such that `(valueLaw (rr k)).real (Iio p) = 1 - rr k 0 / (p - m)` for every `p >
β`.

Inspired by Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of
Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1 and
Definition 2. This one-buyer alternative is derived here. Its tail formula has no `m > 1`
requirement and is not the paper's criticality condition.
