# Sird Step

One discrete-time SIRD step with mobility exchange `E` (`exchange`):
`S_i' = S_i - β_i S_i I_i + E_i(S)`, `I_i' = I_i + β_i S_i I_i - γ_i I_i + E_i(I)` and
`R_i' = R_i + (1 - λ_i) γ_i I_i + E_i(R)`, where `λ_i` is the mortality of region `i`.
