# Existence of a finite binding price at the capped lexicographic maximizer

Let base
curves `r i` be concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on
`[0, a i]`, and linear `(r i (a i)) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥ 0`,
`IsLexMax r a r₀ x`, strict endpoint sum `(r₀ + ∑ i, (x i).2) + ∑ i, g_i(0) < 1` (where `g_i =
hullChop (r i) (a i) (x i).1 (x i).2`), and some buyer `k` below its cap (`(x k).1 < r k (a
k)`), there exists a finite price `β > 1` where the independent-buyer expected anonymous receipt
under `chopLaws r a r₀ x` equals `1` at `β` and is strictly less than `1` for every `p > β`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.2 and Definition 2.
