# Mean resistant population

For `n` initial sensitive cells and time `t`,
`Φ₁ⁿ(t) = n^(1-α) e^(λ₁ t) (1 - e^((λ₀-λ₁) t)) / (λ₁ - λ₀)`, with `Real.rpow` for `n^(1-α)` and
Lean's `x / 0 = 0` when `λ₁ = λ₀`. It is the right-hand side of the source's Eq. (2.3).

## Sources

- K. Leder, R. Sun, Z. Wang and X. Zhang, *Parameter estimation from single patient, single time-point sequencing data of recurrent tumors*, Journal of Mathematical Biology 89(5) (2024), 51, <https://doi.org/10.1007/s00285-024-02149-x>; numbering from arXiv:2403.13081v1, Section 2.3, Eq. (2.3).
