# Rao Blackwell Estimate

For an observed exposure estimate `x`, a known standard error `σ`, a randomization scale `η`
and a threshold `λ`, the Rao–Blackwellized exposure estimate
`β̂_RB = x - (σ / η) (φ(A₊) - φ(A₋)) / (1 - Φ(A₊) + Φ(A₋))`, where `φ` and `Φ` are the standard
normal density and distribution function, `A₊ = -x / (ση) + λ / η` and `A₋ = -x / (ση) - λ / η`,
with `x / 0 = 0`; for `η = 0` the estimate is therefore `x` (Xie et al. 2026, Section 3.2).
