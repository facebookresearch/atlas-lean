# Oracle Residual correlation eq

Under `LogMoments`, for `n > 1`, distinct `l,m` and `σ_ll,σ_mm > 0`,
the off-diagonal population correlation of the oracle residuals is
`Cov(Y_il,Y_im) / √(Var(Y_il) Var(Y_im)) = σ_lm / √((σ_ll + ν)(σ_mm + ν))`.
Here `ν = Var(E_il) ≥ 0` follows from the model. The common centering factor cancels, not the
noise variance. This is not the sample estimate.
