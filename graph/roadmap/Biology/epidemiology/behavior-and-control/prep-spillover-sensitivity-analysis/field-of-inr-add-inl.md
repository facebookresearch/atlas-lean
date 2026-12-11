# Rate of change of a group size

For parameters `P`, a prevalence map `r`, a state `x`
and a group `j`, the susceptible and infected entries of `fieldOf P r x` add up to
`P.recruit j - P.mu * groupSize x j - P.delta j * x (Sum.inl j)`, that is
`N_j' = Π_j - μ N_j - δ_j I_j` with `Π_j = P.recruit j`, `μ = P.mu`, `δ_j = P.delta j`,
`N_j = groupSize x j` and `I_j = x (Sum.inl j)`.
