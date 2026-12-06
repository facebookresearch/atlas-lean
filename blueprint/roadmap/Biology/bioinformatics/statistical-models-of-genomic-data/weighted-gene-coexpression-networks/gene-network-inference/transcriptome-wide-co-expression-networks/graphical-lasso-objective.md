# Graphical Lasso Objective

The weighted graphical lasso objective `−log det Θ + tr(SΘ) + Σ_{r,c} |Λ_rc Θ_rc|` of matrices
`S`, `Λ`, `Θ`; the penalty sums over all ordered pairs, diagonal included. It is meant for
positive definite `Θ`; elsewhere `Real.log` uses `log 0 = 0` and `log x = log |x|`.
