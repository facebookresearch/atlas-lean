# The cuts of Lemma 8

Let `n` buyers (possibly none) have curves `rᵢ` continuous and
concave on `[0, 1]` with `rᵢ(0) ≥ 0`, and knots `0 < aᵢ < 1` such that `rᵢ` is nondecreasing on
`[0, aᵢ]`, linear on `[aᵢ, 1]` from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`, and `aᵢ < rᵢ(aᵢ)`. Let `r₀` be a
real number with `r₀ + ∑ᵢ rᵢ(0) ≤ 1 ≤ r₀ + ∑ᵢ rᵢ(aᵢ)`. Then `r₀ + ∑ᵢ rᵢ(0) = 1`, or there are
`θ > 1` and `z` with, for every `i`, `0 ≤ zᵢ ≤ aᵢ`, `θ zᵢ ≤ rᵢ(zᵢ)`, `rᵢ(aᵢ)/aᵢ ≤ θ` if
`zᵢ < aᵢ`, and `rᵢ(w) - rᵢ(zᵢ) ≤ θ (w - zᵢ)` for all `w ∈ [zᵢ, aᵢ]`, and with
`r₀ + ∑ᵢ rᵢ(zᵢ) = 1`. The theorem asserts neither exclusivity of the alternatives nor uniqueness
of the witnesses.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.3, Algorithm 4, lines 1–10, as an existence statement. The paper starts with a feasible instance with `r₀(0) ≥ 1/2` and `r₀(0) + ∑ᵢ rᵢ(qᵢ) > 1`. At its maximal ex ante threshold, Algorithm 4 chooses the cuts so that `r₀(0) + ∑ᵢ rᵢ(zᵢ) = 1`.
