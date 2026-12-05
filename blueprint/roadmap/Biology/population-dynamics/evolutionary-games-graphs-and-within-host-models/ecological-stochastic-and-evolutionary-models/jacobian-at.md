# Jacobian matrix of the dual-fear SIP model at given fear levels

At fear levels `k₁, k₂`
and state `(S, I, P)`, the matrix `J` with entries
`J₁₁ = b₀ (K - 2 S - I) / (K (1 + k₁ P)) - a₀ - r d₀ S^(r - 1) P - e₀ I / (1 + k₂ P)`,
`J₁₂ = -b₀ S / (K (1 + k₁ P)) - e₀ S / (1 + k₂ P)`,
`J₁₃ = k₁ b₀ S (S + I - K) / (K (1 + k₁ P)²) - d₀ Sʳ + k₂ e₀ S I / (1 + k₂ P)²`,
`J₂₁ = e₀ I / (1 + k₂ P)`, `J₂₂ = e₀ S / (1 + k₂ P) - a₁ - d₁ P`,
`J₂₃ = -k₂ e₀ S I / (1 + k₂ P)² - d₁ I`, `J₃₁ = r d₂ S^(r - 1) P`, `J₃₂ = d₃ P` and
`J₃₃ = -a₂ + d₂ Sʳ + d₃ I`, for all real `S, I, P`, with `Sʳ` and `S^(r - 1)` read as `0` for
`S ≤ 0` and a quotient by `0` read as `0`.

The source's version: the Jacobian matrix of model (1) of Section 4.2, at the fear levels of the
parameters and densities with `S > 0`.

## Sources

- Antwi-Fordjour, Westmoreland and Bearden (2024), arXiv:2308.06772, Section 4.2.
