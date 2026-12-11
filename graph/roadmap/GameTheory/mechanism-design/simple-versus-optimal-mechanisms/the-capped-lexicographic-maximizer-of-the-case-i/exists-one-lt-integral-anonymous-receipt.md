# No feasible capped intercept raise at the lexicographic maximizer

Let base curves `r i`
be concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`,
and linear `(r i (a i)) * (1 - q) / (1 - a i)` on `[a i, 1]`, with `r₀ ≥ 0` and `IsLexMax r a r₀
x`. Put `g_k = hullChop (r k) (a k) (x k).1 (x k).2`. If `(x k).1 < r k (a k)` and `g_k 0 < c ≤
g_k (a k)`, then there exists a finite price `p > 1` where replacing buyer `k` by `interceptHull
g_k c` gives expected `anonymousReceipt` strictly above `1`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1.
