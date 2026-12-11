# The raise is continuous

Let `r` be concave and continuous on `[0, 1]` with `r(0) ≥ 0`,
knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and `r(q) = r(a) (1 - q)/(1 - a)` on `[a, 1]`. If
`q₀ ∈ (0, 1)` and `r(0) < c ≤ supportIntercept r q₀`, then `interceptHull r c` is continuous on
the closed interval `[0, 1]`.

Concavity gives continuity on `(0, 1)`. At `0` the hull is squeezed between a chord and
`r + (c - r(0))`; at `1` it agrees with `r` near `1`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1 (first bullet), the context of the raise; this continuity statement is a supporting fact of this library.
