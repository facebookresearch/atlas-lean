# Means of the preliminary estimators

Let $\mu$ be a probability measure, let $X$ be a
design matrix with $X^{\mathsf T}X$ invertible, suppose there is at least one taxon, and let the
centered log counts follow
$y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$ with integrable errors of mean zero. With
$\delta=(X^{\mathsf T}X)^{-1}X^{\mathsf T}\theta$ (`commonShift`), the preliminary estimators
$\theta^*=(I-P)\bar y$ and $\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)$, where
$P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar y_i=d^{-1}\sum_jy_{ij}$, satisfy

$$\mathbb E\theta^*=\theta-X\delta\qquad\text{and}\qquad
\mathbb E\beta_j^*=\beta_j+\delta\quad\text{for every taxon }j.$$

In particular a taxon with $\beta_{jk}=0$ has $\mathbb E\beta_{jk}^*=\delta_k$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (4), (6) and (7).
