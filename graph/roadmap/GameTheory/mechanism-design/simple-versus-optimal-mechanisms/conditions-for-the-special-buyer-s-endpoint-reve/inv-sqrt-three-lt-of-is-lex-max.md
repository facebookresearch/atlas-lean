# Special-buyer endpoint bound under strict endpoint slack and an unsaturated buyer

Let
base curves `r i` be concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`,
monotone on `[0, a i]`, and linear `r i (a i) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥
0`, `IsLexMax r a r₀ x`, strict endpoint sum `(r₀ + ∑ i, (x i).2) + ∑ i, g_i(0) < 1` (where `g_i
= hullChop (r i) (a i) (x i).1 (x i).2`), and some buyer `k` strictly below its cap (`(x k).1 <
r k (a k)`), we have `1 / √3 < r₀ + ∑ i, (x i).2`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Lemma 11 (critical-price bound, used in Case I.2 of Lemma 7); this capped-maximizer implication is derived here.
