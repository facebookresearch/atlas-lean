# Equation for the infected level

For any parameters `P` and any state `x`,
`I₁' + I₂' = (β (S + δ S₁) - γ) I` with `γ = μ + μ' + α`: the entries `.inl 0` and `.inl 1` of
`field P x` sum to `(β (x (.inr 0) + δ x (.inr 1)) - γ) * infected x`.

## Sources

- Yong, Hoseana and Owen, arXiv:2309.00219v1 (2023), Section 2, Eq. (2).
