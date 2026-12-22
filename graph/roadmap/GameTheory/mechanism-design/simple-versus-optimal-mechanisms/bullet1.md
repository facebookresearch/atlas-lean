# Feasible intercept raise below a strict supporting-line cutoff

For `N` buyers with
curves `rr i` continuous on `[0, 1]` and `0 ≤ rr i 0`, buyer `k` having `Lemma2Shape (rr k) a`,
`q₀ ∈ (0, 1)` with `rr k 0 < supportIntercept (rr k) q₀`, `rr k 0 < rr k a`, `1 < β < rr k q₀ /
q₀`, `apCurve rr p ≤ 1` for all `p > 1`, `apCurve rr p < 1` for all `p > β`, and `∑ i, rr i 0 <
1`: there exists `c > rr k 0` such that `apCurve (Function.update rr k (interceptHull (rr k) c))
p ≤ 1` for all `p > 1` and `Lemma2Shape (interceptHull (rr k) c) a`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3 (Case I.1, first bullet).
