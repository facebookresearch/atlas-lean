# Solution of the closed loop of the SIRS epidemic population game

For parameters `P` and a
perturbation `Q`, functions `I R q : ℝ → ℝ` and `x : ℝ → Fin n → ℝ` solve the closed loop on
`[0, ∞)` when at every `t ≥ 0`, with derivatives within `[0, ∞)`,
`İ = (𝓑 (1 - I - R) - σ) I`, `Ṙ = γ I - ω R`,
`q̇ = κ ((Î - I) + η (log I - log Î) + υ² (β̄ - 𝓑) + (𝓑 / γ) (R - R̂) (1 - η - R))` and
`ẋ = C(r - c(I)) - x`, where `𝓑 = β⃗ ⬝ᵥ x`, `σ = γ + θ`, `ω = ψ + θ`, `η = ω / (ω + γ)`,
`Î = η (1 - σ / 𝓑)`, `R̂ = (1 - η) (1 - σ / 𝓑)`, `C = choice Q`, `r = q β⃗ + r̄ + c̃(I) - c̃(Ī)`,
`c̃ᵢ = cᵢ - cₙ` and `Ī = η (1 - σ / β̄)`. The logarithm is `Real.log` (`log 0 = 0` and
`log (-a) = log a`), and division by `0` gives `0`.

## Sources

- S. Park, J. Certório, N. C. Martins and R. J. La, *Epidemic population games and perturbed best response dynamics*, IEEE Trans. Automat. Control 70 (2025); arXiv:2401.15475, Section I-B (the model (EPGa)–(EPGd) and the dynamics (PBR EDM)), Sections I-A and I-C (the payoff `p = r - c(I)` of (1) and the differentials `c̃` of (8)) and Section III (the functions `G` and `H` of the payoff mechanism, (12a)–(12b)).
