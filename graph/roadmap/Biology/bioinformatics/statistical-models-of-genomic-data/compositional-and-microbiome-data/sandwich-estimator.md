# Sandwich variance estimator

For a design matrix $X$, centered log counts $y$, a
sample-specific bias $\theta^*$ and coefficients $\beta^*$, the estimator for taxon $j$ is

$$\hat\Sigma_j=(X^{\mathsf T}X)^{-1}
\Bigl(\sum_{i}\bigl(y_{ij}-\theta_i^*-\beta_j^{*\mathsf T}x_i\bigr)^2x_ix_i^{\mathsf T}\Bigr)
(X^{\mathsf T}X)^{-1}.$$

When $X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix, so the Lean
value of $\hat\Sigma_j$ is $0$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (10).
