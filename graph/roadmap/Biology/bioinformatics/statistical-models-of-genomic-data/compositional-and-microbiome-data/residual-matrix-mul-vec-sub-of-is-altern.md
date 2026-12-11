# Only a fitted error in θ survives

Suppose $X^{\mathsf T}X$ is invertible and there is
at least one taxon, and the centered log counts follow
$y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$. Then every fixed point
$(\theta^*,\beta^*)$ of the alternating algorithm satisfies

$$(I-P)(\theta^*-\theta)=(I-P)\bar\epsilon,\qquad\bar\epsilon_i=\frac1d\sum_{j=1}^d\epsilon_{ij},$$

with $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$: the error of $\theta^*$ outside the column space of
$X$ is that of the mean error over taxa. This is a pointwise identity.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (5) and the rearrangement after it.
