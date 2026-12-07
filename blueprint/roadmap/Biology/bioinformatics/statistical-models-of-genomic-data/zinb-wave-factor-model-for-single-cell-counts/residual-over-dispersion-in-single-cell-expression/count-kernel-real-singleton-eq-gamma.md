# The BASiCS negative binomial likelihood

For cell normalization `φ ≥ 0`, mean expression
`μ ≥ 0`, technical effect `w ≥ 0` and over-dispersion `δ > 0`, write `m = φ μ w`. The count law
after integrating out the biological effect gives count `k` the probability
`Γ(k + 1/δ) / (Γ(1/δ) k!) · ((1/δ) / (m + 1/δ))^{1/δ} · (m / (m + 1/δ))ᵏ`.
