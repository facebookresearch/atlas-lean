# Correlation

Pearson correlation coefficient of two real-valued random variables:
`Cov(X, Y) / √(Var X * Var Y)`. Mathlib provides `variance` and `covariance` but no
correlation primitive, so this is defined here for the Moran statement.
