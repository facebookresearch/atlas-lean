# Solution of the normalized SIRS model with disease mortality

For parameters `P` and a
transmission rate `𝓑`, the infectious and recovered fractions `I` and `R` solve the model on
`t ≥ 0`: at every `t ≥ 0`, `I' = (𝓑 S + δ I - σ) I` and `R' = γ I - ω R + δ R I`, where
`S = 1 - I - R` is the susceptible fraction, `σ = g + γ + ζ + δ`, `ω = g + ψ + ζ` and
`g = θ - ζ`. Derivatives are taken within `[0, ∞)`, so the one at `t = 0` is a right derivative.
The definition takes any real parameters and `𝓑`, and does not require `I` or `R` to lie in
`[0, 1]`.

## Sources

- J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953, Section III.A, the model (7a)–(7b), with `S = 1 - I - R` for the fractions of the population. The right derivative at `t = 0` is not stated in the cited source.
