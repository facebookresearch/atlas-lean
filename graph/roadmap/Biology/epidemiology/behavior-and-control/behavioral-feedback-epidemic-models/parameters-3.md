# Parameters of the normalized SIRS model with disease mortality

The birth rate `θ`, the
natural death rate `ζ`, the recovery rate `γ`, the waning-immunity rate `ψ` and the disease death
rate `δ`. The model uses them through `g = θ - ζ`, `σ = g + γ + ζ + δ` and `ω = g + ψ + ζ`
(`Parameters.g`, `Parameters.σ`, `Parameters.ω`). Any real values are allowed.

## Sources

- J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953, Section III.A (the rates `θ`, `ζ`, `γ`, `ψ` and `δ`, with `g := θ - ζ`, `σ := g + σ̄`, `σ̄ := γ + ζ + δ`, `ω := g + ω̄` and `ω̄ := ψ + ζ`).
