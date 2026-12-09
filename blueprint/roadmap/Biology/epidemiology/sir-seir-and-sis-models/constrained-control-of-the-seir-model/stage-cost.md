# Quadratic stage cost

For a weight `λ` (the source takes `λ ∈ (0, 1]`), a state
`x = (S, E, I)` and an input value `u = (β, γ)`,
`ℓ(x, u) = λ (E² + I²) + (1 - λ) ((β - β_nom)² + (γ - γ_nom)²)`, that is,
`λ ‖x‖²_Q + (1 - λ) ‖u - u_nom‖²` with `Q = diag(0, 1, 1)` and `u_nom = (β_nom, γ_nom)`.

## Sources

- Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 3.1, (6).
