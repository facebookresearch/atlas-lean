# Normalization of the equal-revenue buyer mass to one

For `n` curves with `Lemma2Shape
(r i) (a i)` and `a i < r i (a i)`, `1 / 2 ≤ r₀`, and `apRevenueAt (Fin.cons (equalRevenueLaw
r₀) (fun i => valueLaw (r i))) p ≤ 1` for all `p > 1`: there exist cuts `z : Fin n → ℝ` with `0
≤ z i ≤ a i` such that `virtualObjective r₀ r ≤ virtualObjective 1 (fun i => shift (r i) (a i)
(z i))` and `apRevenueAt (Fin.cons (equalRevenueLaw 1) (fun i => valueLaw (shift (r i) (a i) (z
i)))) p ≤ 1` for every `p > 1`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3 (Lemma 8).
