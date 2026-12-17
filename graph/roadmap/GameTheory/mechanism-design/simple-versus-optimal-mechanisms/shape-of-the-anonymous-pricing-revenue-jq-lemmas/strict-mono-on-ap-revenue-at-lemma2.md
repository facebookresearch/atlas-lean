# Strict increase up to the linear-tail cutoff prices

Let `r i` be concave and continuous on
`[0, 1]` with `r i 0 ≥ 0`, `0 < a i < 1`, linear from `(a i, r i (a i))` to `(1, 0)` with
`r i (a i) > 0`, and `r₀ ≥ 0` with `r₀ > 0 ∨ 0 < n`. Then `apRevenueAt` for
`Fin.cons (equalRevenueLaw r₀) (fun i => valueLaw (r i))` is strictly increasing on
`{p | 0 < p ∧ ∀ i, p ≤ r i (a i) / a i}`.

## Sources

- Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Lemma 9 (Jin et al. state strict increase for `1 < p < minᵢ vᵢ` in their instance; under the curve hypotheses above, strict increase holds for every `p > 0` with `p ≤ rᵢ(aᵢ) / aᵢ` for every ordinary buyer, assuming `r₀ > 0` or there is at least one ordinary buyer).
