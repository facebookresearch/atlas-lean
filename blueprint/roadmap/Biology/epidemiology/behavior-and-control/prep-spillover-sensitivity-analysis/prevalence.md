# Prevalence

For a state `x : G ⊕ G → ℝ` (infected `I_m = x (Sum.inl m)`, susceptible
`S_m = x (Sum.inr m)`), the prevalence of group `m` is `I_m / N_m` with `N_m = S_m + I_m`, with
Lean's convention `I_m / 0 = 0`.
