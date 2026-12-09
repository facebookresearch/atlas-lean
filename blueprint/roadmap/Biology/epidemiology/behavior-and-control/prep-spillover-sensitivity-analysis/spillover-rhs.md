# The right-hand side of the PrEP spillover equations

For parameters `P`, a group `k`, a
state `X` (infected `I_j = X (Sum.inl j)`, susceptible `S_j = X (Sum.inr j)`, group sizes
`N_m = groupSize X m`) and a sensitivity `ϑ` (with `σ_j = ϑ (Sum.inr j)` and
`γ_j = ϑ (Sum.inl j)`), write `ε_j = P.prep j`, `B = P.contact`, `μ = P.mu`,
`λ_j = ∑_m B j m * I_m / N_m`, `Λ_j = ∑_m B j m * γ_m / N_m` and
`Q_j = (1 - ε_j) * (Λ_j * S_j + λ_j * σ_j)`, and let `D_j` be `λ_j * S_j` if `j = k` and `0`
otherwise. The entries are `Q_j - D_j - μ γ_j` at `Sum.inl j` and `D_j - Q_j - μ σ_j` at
`Sum.inr j`.
