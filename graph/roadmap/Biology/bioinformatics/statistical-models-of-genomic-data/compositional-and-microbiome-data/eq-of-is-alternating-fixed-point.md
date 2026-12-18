# Fixed-point equation for θ

Suppose $X^{\mathsf T}X$ is invertible and there is at least
one taxon, and the centered log counts follow
$y_{ij}=\theta_i+\beta_j^{\mathsf T}x_i+\epsilon_{ij}$ for a vector $\theta$, coefficient vectors
$\beta_j$ and errors $\epsilon_{ij}$. Then every fixed point $(\theta^*,\beta^*)$ of the
alternating algorithm for these centered log counts satisfies

$$\theta^*=(I-P)\theta+P\theta^*+(I-P)\bar\epsilon,$$

with $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar\epsilon_i=d^{-1}\sum_j\epsilon_{ij}$. This is
a pointwise identity.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equation (5).
