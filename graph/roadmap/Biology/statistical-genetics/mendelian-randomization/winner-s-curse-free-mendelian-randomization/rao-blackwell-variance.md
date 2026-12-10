# Rao Blackwell Variance

For an observed exposure estimate `x`, a known standard error `σ`, a randomization scale `η`
and a threshold `λ`, the variance estimate
`σ² [1 - (A₊ φ(A₊) - A₋ φ(A₋)) / (η² (1 - Φ(A₊) + Φ(A₋)))
+ ((φ(A₊) - φ(A₋)) / (1 - Φ(A₊) + Φ(A₋)))² / η²]`, where `φ` and `Φ` are the standard normal
density and distribution function, `A₊ = -x / (ση) + λ / η` and `A₋ = -x / (ση) - λ / η`, with
`x / 0 = 0`; for `η = 0` the variance estimate is therefore `σ²` (Xie et al. 2026, Section 3.2).
Its conditional mean given selection is the conditional variance of the Rao–Blackwellized
exposure estimate, as stated in "Rao–Blackwellized exposure effect under randomized instrument
selection".
