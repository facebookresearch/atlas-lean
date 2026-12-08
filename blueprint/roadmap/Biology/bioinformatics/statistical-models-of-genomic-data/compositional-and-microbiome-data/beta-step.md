# β-update of the alternating algorithm

For a design matrix $X$, centered log counts
$y$ and a sample-specific bias $\theta$, the coefficients of each taxon $j$ are computed from its
bias-corrected column $y_j-\theta$:

$$\beta_j\leftarrow(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta).$$

When $X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix, so the update
gives $0$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1.
