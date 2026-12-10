# Derivative of the epidemic storage function along the closed loop

Let the parameters `P`
satisfy `γ > 0`, `ω > 0` and `κ ≠ 0`, and let `I`, `R`, `𝓑 : ℝ → ℝ`, a set `s` and a time `t` with
`I(t) > 0`, `𝓑(t) > 0` and `σ < 𝓑(t)` be such that, within `s` at `t`,
`İ = (𝓑 (1 - I - R) - σ) I`, `Ṙ = γ I - ω R` and `𝓑` has derivative `Ḃ`. Then
`τ ↦ 𝒮(I(τ), R(τ), 𝓑(τ))` (`Parameters.epgStorage`) has derivative
`-(𝓑 I - η (𝓑 - σ))² - (ω / γ) (𝓑 R - (1 - η) (𝓑 - σ))² - (G(I, R, 𝓑) / κ) Ḃ` within `s` at `t`,
where `G` is the planner's rate `Parameters.plannerRate`.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Appendix B, the epidemic part of the relation (28). The identity for the epidemic part alone is not stated in the cited source.
