# No feasible continuous raise at the capped lexicographic maximizer

Under the Lemma 2
base-curve hypotheses and `IsLexMax r a r₀ x` with `r₀ ≥ 0`, if `(x k).1 < r k (a k)`, `c > g_k
0`, and `interceptHull g_k c` is continuous on `[0, 1]` (where `g_k = hullChop (r k) (a k) (x
k).1 (x k).2`), then there exists a finite price `p > 1` where replacing buyer `k` by
`interceptHull g_k c` gives expected `anonymousReceipt` strictly above `1`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1.
