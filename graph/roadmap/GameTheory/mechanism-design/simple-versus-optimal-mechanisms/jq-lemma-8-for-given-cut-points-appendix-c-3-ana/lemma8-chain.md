# Anonymous-pricing revenue comparison on a cut-selling price set after shifting

For `n`
curves with `Lemma2Shape (r i) (a i)` and `a i < r i (a i)`, cuts `0 ≤ z i ≤ a i`, `1 / 2 ≤ r₀`,
`r₀ + ∑ i, r i (z i) = 1`, and a price set `T ⊆ (1, ∞)` where every `p ∈ T` satisfies `p * z i ≤
r i (z i)`, every `i` with `z i < a i` has `r i (a i) / a i ∈ T`, and the original instance
`(equalRevenueLaw r₀, valueLaw (r i))` has `apRevenueAt ... p ≤ 1` for all `p ∈ T`: at every `p
∈ T`, the shifted instance `(equalRevenueLaw 1, valueLaw (shift (r i) (a i) (z i)))` earns at
most the original instance's `apRevenueAt` at `p`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Appendix C.3 (Lemma 8, Analysis III, Case II, and Lemma 29); generalized here from `T = (1, θ]` to any price set `T ⊆ (1, ∞)` satisfying the cut and peak hypotheses.
