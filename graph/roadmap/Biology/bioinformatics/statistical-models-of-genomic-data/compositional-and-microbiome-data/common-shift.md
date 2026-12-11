# Common shift of the preliminary coefficients

For a design matrix $X$ and a
sample-specific bias $\theta$,

$$\delta=(X^{\mathsf T}X)^{-1}X^{\mathsf T}\theta.$$

When $X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix, so $\delta=0$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (6) and (7).
