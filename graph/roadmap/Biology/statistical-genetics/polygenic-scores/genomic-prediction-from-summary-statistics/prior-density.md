# Prior Density

Joint prior density relative to parameter volume: `0` unless every `σ_k²`, `ψ_j` and `δ_j` is
positive, and otherwise
`∏_k σ_k⁻² · ∏_j Gamma(ψ_j; a, δ_j) Gamma(δ_j; b, φ) · ∏_k ∏_j N(β_kj; 0, σ_k² ψ_{marker k j} / N_k)`.
Gamma arguments are shape and rate. Given the shared scales and residual variances, all effect
coordinates are independent; the gamma pairs are independent across global SNPs. `marker` aligns
each population's SNPs to global identities, so every occurrence uses the same `ψ_j`; `φ` is
global.
