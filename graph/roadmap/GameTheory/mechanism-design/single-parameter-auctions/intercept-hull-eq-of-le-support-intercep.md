# The raise does not change the curve beyond a supporting point

Let `r` be concave and
continuous on `[0, 1]` with `r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and
`r(q) = r(a) (1 - q)/(1 - a)` on `[a, 1]`. If `q₀ ∈ (0, 1)` and `c ≤ supportIntercept r q₀`, then
`interceptHull r c q = r(q)` for every `q ∈ [q₀, 1]`.

No lower bound on `c` is needed. The interval need not be the largest one on which the hull
equals `r`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1 (first bullet; Figure 6(a)), where the raised curve keeps the original curve beyond the tangent point; here the tangent point is replaced by the threshold `c ≤ supportIntercept r q₀`.
