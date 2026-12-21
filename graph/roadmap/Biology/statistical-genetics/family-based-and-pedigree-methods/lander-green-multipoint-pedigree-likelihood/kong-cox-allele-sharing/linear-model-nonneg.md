# Admissible range of `δ`

**Admissible range of `δ`** (Kong and Cox 1997, bound on `δ`). Let `V` be a finite set, let
`P₀ : V → ℝ` be nonnegative (not required to sum to `1`), and let `S : V → ℝ` have weighted mean
`μ = ∑_v P₀(v) S(v)` and positive weighted variance `σ² = ∑_v P₀(v) (S(v) - μ)² > 0` (computed
without renormalization), with `Z(v) = (S(v) - μ) / σ`. Let `a` be a lower bound for `S` on the
positive support of `P₀` (`a ≤ S(v)` whenever `P₀(v) > 0`), and let `γ > 0` and `δ ≥ 0` satisfy
`δ γ (μ - a) ≤ σ`. Then `P₀(v) (1 + δ γ Z(v)) ≥ 0` for every `v`.

## Sources

- Kong and Cox (1997), the bound `δ ≤ σ / (γ (μ - a))`.
