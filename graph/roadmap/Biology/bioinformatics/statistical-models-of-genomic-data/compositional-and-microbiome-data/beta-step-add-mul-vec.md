# Shifting θ by a fitted vector shifts every coefficient vector equally

If
$X^{\mathsf T}X$ is invertible, then for every vector $\gamma$ of covariate coefficients the
β-update at $\theta+X\gamma$ is the β-update at $\theta$ minus $\gamma$, for every taxon:

$$(X^{\mathsf T}X)^{-1}X^{\mathsf T}\bigl(y_j-\theta-X\gamma\bigr)
=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta)-\gamma.$$
