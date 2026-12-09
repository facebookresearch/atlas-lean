# Vector Field

The diagnostic-test SIR vector field, in coordinate order `(S, Q_S, I, Q_I, R, Q_R)`, with
the mixing population `M = N - Q_S - Q_I - Q_R`:

- `S' = -β S I / M + α R + φ (1 - τ_B) Q_S - ρ (1 - τ_A) S`,
- `Q_S' = ρ (1 - τ_A) S - φ (1 - τ_B) Q_S`,
- `I' = β S I / M - ρ σ_A I - γ I`,
- `Q_I' = ρ σ_A I - γ Q_I`,
- `R' = γ (I + Q_I) - ρ (1 - τ_A) R + φ σ_B Q_R - α R`,
- `Q_R' = ρ (1 - τ_A) R - φ σ_B Q_R`.

Transmission is defined on the domain `N - Q_S - Q_I - Q_R > 0`.
