# The standardization is a constrained least-squares fit

For one gene with expression
values `y` on at least one sample, ComBat's estimates `α̂`, `β̂` and `γ̃` (as in `adjust`, from
the least-squares coefficients `B` of `y` on the batch indicators and the covariates:
`α̂ = ∑ i, (n i / N) B i`, `β̂` the covariate coefficients and `γ̃ i = B i - α̂`) satisfy the
constraint `∑ i, n i * γ̃ i = 0` and minimize the residual sum of squares
`∑ s, (y s - α - ∑ k, x s k * β k - γ (batch s)) ^ 2` over all `α`, `β` and `γ`; and they are
the only minimizer that satisfies the constraint. The design is assumed identifiable: no
combination of batch effects `b` and covariate coefficients `c` vanishes on every sample unless
both are zero, which forces every batch to have a sample.
