# The multigroup field with a prevalence map

For parameters `P` (recruitment
`Π_j = P.recruit j`, death rates `μ = P.mu` and `δ_j = P.delta j`, PrEP fractions
`ε_j = P.prep j`, transmission matrix `B = P.contact`), a prevalence map `r` and a state `x`
(infected `I_j = x (Sum.inl j)`, susceptible `S_j = x (Sum.inr j)`), with the force of infection
`λ_j = ∑_m B j m * r x m`, the field is
`I_j' = (1 - ε_j) λ_j S_j - (μ + δ_j) I_j` and `S_j' = Π_j - (1 - ε_j) λ_j S_j - μ S_j`.
