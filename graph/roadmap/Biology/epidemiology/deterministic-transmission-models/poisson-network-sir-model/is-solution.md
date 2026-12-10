# Is Solution

`(S, I, R)` solves the closed Poisson-network SIR system with mean degree `μ`, per-edge
transmission rate `β`, recovery rate `γ`, and initial infected size `ρ`. We require `S(0) = 1`,
`I(0) = ρ`, and, at every `t ≥ 0`, `S(t) > 0`, `S' = F(t)`, `I' = -F(t) - γ * I(t)`, and
`R(t) = 1 + ρ - S(t) - I(t)`, where `F(t) = susceptibleRhs (μ * β) (β + γ) ρ (S(t))`.
