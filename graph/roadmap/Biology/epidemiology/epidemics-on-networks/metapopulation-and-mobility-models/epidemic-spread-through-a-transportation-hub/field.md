# Field

Right-hand side of the hub-and-cities SIRS system:
`Ṡ_T = -β_T(N_T) S_T I_T + η_T R_T + φ ∑ S_j - p S_T`,
`İ_T = β_T(N_T) S_T I_T - γ_T I_T + αφ ∑ I_j - p I_T`,
`Ṙ_T = γ_T I_T - η_T R_T + φ ∑ R_j - p R_T`, and in city `k`,
`Ṡ_k = A - β(N_k) S_k I_k - (μ + φ) S_k + η R_k + (p/N) S_T`,
`İ_k = β(N_k) S_k I_k - (μ + γ + αφ) I_k + (p/N) I_T`,
`Ṙ_k = γ I_k - (η + μ + φ) R_k + (p/N) R_T`, where `N_T` and `N_k` are the total populations
`S + I + R` in transit and in city `k`, and each sum runs over the `N` cities `j`.
