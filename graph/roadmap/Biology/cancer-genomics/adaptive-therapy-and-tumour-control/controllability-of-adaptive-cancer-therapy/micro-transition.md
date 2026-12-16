# Microscopic transition function

For a transition size `ε`, a growth rate `μ`, a death
parameter `λ` (here `lam`, with `λ ∈ [0, 1)` in the source) and `δ ≠ 0`,
`Φ^ε_δ(y) = μ (1 - e^(ε (y ^ δ - 1) / δ)) / ((1 + λ) e^(ε (y ^ δ - 1) / δ) + 1 - λ)`; at `δ = 0`
Lean's division by zero gives a meaningless value.

## Sources

- A. Medaglia et al., arXiv:2110.05814, Section 2.1, equation (2).
