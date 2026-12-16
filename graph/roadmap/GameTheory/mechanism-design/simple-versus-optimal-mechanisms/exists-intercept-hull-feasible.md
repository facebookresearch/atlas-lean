# Feasible positive intercept raise at a supporting point (Case I.1, first bullet)

Let
`N` independent buyers have laws `valueLaw (rr i)` where every `rr i` is concave and continuous
on `[0, 1]` with `rr i 0 ≥ 0` and `∑ i, rr i 0 < 1`. Suppose buyer `k` has the Lemma 2 shape
with knot `a ∈ (0, 1)` (monotone on `[0, a]`, linear from `(a, rr k a)` to `(1, 0)`), `q₀ ∈ (0, 1)`
satisfies `rr k 0 < supportIntercept (rr k) q₀`, `rr k 0 < rr k a`, `1 < β < rr k q₀ / q₀`, the
expected anonymous receipt is at most `1` at every finite price `p > 1` and strictly below `1` at
every price `p > β`. Then there exists `c > rr k 0` such that replacing `rr k` by
`interceptHull (rr k) c` preserves expected receipt `≤ 1` at every finite price `p > 1` and keeps
the Lemma 2 shape with the same knot `a`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1 (first bullet; this finite-price sufficiency theorem for arbitrary regular companions is derived here).
