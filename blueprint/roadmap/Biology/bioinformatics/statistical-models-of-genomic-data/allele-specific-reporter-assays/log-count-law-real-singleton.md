# The log-likelihood is a negative binomial regression log-likelihood

The logarithm of the
probability of the RNA counts `y` is a term free of `(β₀, β₁)` plus `nbLogLik θ X o y (β₀, β₁)`,
the negative binomial regression log-likelihood with logarithmic link, design rows `(1, Xᵢ)`,
offsets `oᵢ = log Pᵢ` and size `θ`.
