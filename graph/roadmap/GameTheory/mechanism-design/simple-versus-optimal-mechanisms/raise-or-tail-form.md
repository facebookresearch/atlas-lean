# Feasible intercept raise or rational tail above `β`

For `N` curves `rr i` continuous on
`[0, 1]` with `0 ≤ rr i 0`, buyer `k` having `Lemma2Shape (rr k) a` and `rr k 0 < rr k a`, `1 <
β`, `0 < sellQuantile (rr k) β`, `apCurve rr p ≤ 1` for `p > 1`, `apCurve rr p < 1` for `p > β`,
and `∑ i, rr i 0 < 1`: either there exists `c > rr k 0` keeping `apCurve (Function.update rr k
(interceptHull (rr k) c)) p ≤ 1` for all `p > 1` and `Lemma2Shape (interceptHull (rr k) c) a`,
or there exists `m : ℝ` such that `leftCDF (valueLaw (rr k)) p = 1 - rr k 0 / (p - m)` for every
`p > β`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3 (Case I.1 and Definition 2).
