# Sellers at the capped lexicographic maximizer

Let base curves `r i` be concave and
continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`, and linear `(r
i (a i)) * (1 - q) / (1 - a i)` on `[a i, 1]`, with `r₀ ≥ 0` and `IsLexMax r a r₀ x`. Assume
independent buyers with laws `chopLaws r a r₀ x`, strict endpoint sum `(r₀ + ∑ i, (x i).2) + ∑
i, g_i(0) < 1` (where `g_i = hullChop (r i) (a i) (x i).1 (x i).2`), and a finite price `β > 1`
with expected anonymous receipt `< 1` for every `p > β`. For every buyer `k` selling at `β`
(`(valueLaw g_k).real (Iio β) < 1`), `(x k).1 < r k (a k)` and there exists `m > 1` such that
`g_k(q) = g_k(0) + m * q` on `[0, sellQuantile g_k β]` and `(valueLaw g_k).real (Iio p) = 1 -
g_k(0) / (p - m)` for every `p > β`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.1 and Definition 2.
