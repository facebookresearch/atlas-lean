# Model

The environmental factor hierarchy and its genetic-value prediction maps: `Y = F Λ + E`; the
`k + t` independent univariate mixed models with their Gaussian laws; loading rows
`Λ = ∑ l, W_l a_l + ε` with Gaussian coefficient and residual laws given the scales, precisions and
increments; inverse-gamma scale, `Gamma(ν/2, ν/2)` precision and Gamma increment priors; and the
predictions `G_on = F (∑ l, W_nl a_l)ᵀ`, `F_n = K_no K⁻¹ F` and `G_nn = F_n (∑ l, W_nl a_l)ᵀ`.
The scale index `group` permits either shared or factor-specific regression variances.
