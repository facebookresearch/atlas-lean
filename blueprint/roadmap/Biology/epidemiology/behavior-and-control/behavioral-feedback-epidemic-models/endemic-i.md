# Endemic infectious fraction of the normalized SIRS model with disease mortality

For
parameters `P` and a transmission rate `𝓑`, `Î = (b - √Δ) / (2 δ (𝓑 - δ))`, where
`b = γ 𝓑 + ω (𝓑 - δ) + δ (𝓑 - σ)` (`bCoeff`) and `Δ = b² - 4 δ ω (𝓑 - δ) (𝓑 - σ)`
(`discriminant`). The definition takes any real parameters and `𝓑`, with Lean's conventions
`√x = 0` for `x < 0` and `x / 0 = 0`.

## Sources

- J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953, Section III.D, equation (15) (`Î_𝓑`, with `b_𝓑` and `∆`).
