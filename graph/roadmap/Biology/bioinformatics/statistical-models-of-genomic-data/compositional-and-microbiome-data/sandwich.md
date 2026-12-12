# Sandwich matrix

For a design matrix $X$ with rows $x_i$ and sample weights $w_i$,

$$(X^{\mathsf T}X)^{-1}\Bigl(\sum_i w_i\,x_ix_i^{\mathsf T}\Bigr)(X^{\mathsf T}X)^{-1}.$$

When $X^{\mathsf T}X$ is singular, Mathlib's matrix inverse `⁻¹` (`Matrix.inv`) is the zero
matrix, so the Lean value of the sandwich matrix is $0$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (9) and (10).
