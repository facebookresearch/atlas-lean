# Averaged Belief

Kalman estimation in the averaged model: with observations `y_t = B ψ + z_t` for the fixed true
parameter `ψ`, `B = averagedObservation U h` and unit observation noise, the belief starts at mean
`μ₀` and covariance `U diag(κ(h₁, s), …, κ(hₙ, s)) Uᵀ`, and each step is one Kalman step with
identity dynamics, process covariance `s I`, observation matrix `B` and unit noise covariance. Only
the estimator uses the random-walk prior; the initial mean is arbitrary.
