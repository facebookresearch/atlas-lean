# Preliminary estimator of the sample-specific bias

For a design matrix $X$ and centered
log counts $y$,

$$\theta^*=(I-P)\bar y,\qquad P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T},$$

where $\bar y_i=d^{-1}\sum_j y_{ij}$ is the mean over the $d$ taxa (an empty mean is $0$). When
$X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix, so $P=0$ and
$\theta^*=\bar y$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1 and equation (4).
