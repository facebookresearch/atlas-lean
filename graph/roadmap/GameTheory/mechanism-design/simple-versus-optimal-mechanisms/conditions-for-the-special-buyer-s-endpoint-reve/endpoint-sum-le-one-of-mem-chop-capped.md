# Endpoint revenue sum of a capped feasible parameter

Let base curves `r i` be concave
and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`, and linear
`r i (a i) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥ 0` and `x ∈ chopCapped r a r₀`,
writing `g_i = hullChop (r i) (a i) (x i).1 (x i).2`, we have `(r₀ + ∑ i, (x i).2) + ∑ i, g_i(0)
≤ 1`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Lemma 10 and constraint (C0).
