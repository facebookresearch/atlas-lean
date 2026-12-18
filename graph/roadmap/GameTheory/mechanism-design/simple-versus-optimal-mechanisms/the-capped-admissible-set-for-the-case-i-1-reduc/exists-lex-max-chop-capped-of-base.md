# Capped lexicographic maximizer from a feasible base instance

For continuous `r i` on
`[0, 1]` with `r i 0 ≥ 0`, `r i 1 ≥ 0`, `a i ∈ (0, 1)`, `r i` monotone on `[0, a i]`, `r₀ ≥ 0`,
and feasible base parameters `fun i => (r i 0, 0)`, there exists `x ∈ chopCapped r a r₀` that
maximizes `r₀ + ∑ i, (x i).1` and, among ties, maximizes `r₀ + ∑ i, (x i).2`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1, for the reduction; the capped compactness argument is derived here.
