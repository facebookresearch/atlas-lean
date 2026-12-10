# The sandwich as a product with the least-squares matrix

With
$B=(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $W$ the diagonal matrix of the weights $w_i$, the
sandwich matrix is $BWB^{\mathsf T}$. The identity holds for every design matrix $X$, with
Mathlib's matrix inverse, which is the zero matrix when $X^{\mathsf T}X$ is singular.
