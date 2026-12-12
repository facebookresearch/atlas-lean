# Active sellers at the binding price have positive intercept

Let base curves `r i` be
concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`, and
linear `(r i (a i)) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥ 0`, `IsLexMax r a r₀ x`,
strict endpoint sum `(r₀ + ∑ i, (x i).2) + ∑ i, g_i(0) < 1` (where `g_i = hullChop (r i) (a i)
(x i).1 (x i).2`), and a finite price `β > 1` where the independent-buyer expected anonymous
receipt under `chopLaws r a r₀ x` equals `1` at `β` and is `< 1` on `(β, ∞)`, every buyer `k`
selling at `β` (`(valueLaw g_k).real (Iio β) < 1`) satisfies `0 < g_k(0)`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Case I.2 (Analysis I).
