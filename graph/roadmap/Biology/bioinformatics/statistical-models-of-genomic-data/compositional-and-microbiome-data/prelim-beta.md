# Preliminary coefficient estimators

For a design matrix $X$ and centered log counts $y$,

$$\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)$$

for every taxon $j$, where $\theta^*$ is the preliminary estimator of the sample-specific bias
(`prelimTheta`). When $X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix,
so $\beta_j^*=0$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1 and equation (4).
