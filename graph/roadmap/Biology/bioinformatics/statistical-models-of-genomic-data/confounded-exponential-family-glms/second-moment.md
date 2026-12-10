# Second-moment matrix

For random vectors `u : Ω → ℝ^a` and `v : Ω → ℝ^b` on a measure space
`(Ω, μ)`, `E[u vᵀ]` is the `a × b` matrix with entries `∫ u_i v_j dμ` (Bochner integrals, so an
entry that is not integrable is `0`). For mean-zero vectors it is the cross-covariance matrix, and
`secondMoment μ w w` is the covariance `Σ_w` of a mean-zero `w`.
