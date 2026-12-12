# Lower bound for Autissier's invariant of a period matrix

Let `g ≥ 1`, let `τ` be a
point of the Siegel upper half space `𝔖_g` (`Siegel.upperHalfSpace`), `Y = Im τ`, and `I(τ)`
Autissier's invariant (`Siegel.autissierInvariant`), with values in `(-∞, +∞]`. Let
`λ₁(Y⁻¹) = min_{m ∈ ℤ^g ∖ {0}} √(ᵗm Y⁻¹ m)` be the first minimum of `ℤ^g` for the norm of `Y⁻¹`,
the square root of `Matrix.PosDef.succMin` of `Y⁻¹` at the index `0` (for the positive
definiteness `hYi` of `Y⁻¹`), and put `λ = min(λ₁(Y⁻¹), √(π/(3g)))`. Then, in `EReal`,

$$2 I(\tau) \ge \frac{\pi}{6 \lambda^2} + g \log \lambda + \frac{g}{2} \log \frac{3g}{\pi e}.$$

**Proof sketch.** `½ log ∫ ‖s‖² = -(g/4) log 2` (`Siegel.integral_thetaNorm_sq_mulVec_add`).
Integrating over `y ∈ [0, 1)^g` the bound of `Siegel.integral_log_thetaNorm_sq_add_mulVec_le`
(Jensen's inequality and Parseval's formula) gives `2 ∫ log ‖s‖ ≤ ∫_F log f_Y(2; y) dy`, so
`2 I(τ) ≥ -(g/2) log 2 - ∫_F log f_Y(2; y) dy`, and
`Matrix.PosDef.integral_log_periodizedGaussian_two_le` (Autissier's Proposition 2.4) concludes.

## Sources

- P. Autissier, *Un lemme matriciel effectif*, read in arXiv:1104.5644v1, §3.2, p. 5 (the normalization `log ∫ ‖s‖² dν₁ = -(g/2) log 2`) and p. 6 (the bound for `2I(A; L)`, with `λ`). Autissier takes the period matrix in Siegel's fundamental domain; the computation uses only `τ ∈ 𝔖_g`, and the statement for every `τ ∈ 𝔖_g` is derived here. No source cited here states this step.
