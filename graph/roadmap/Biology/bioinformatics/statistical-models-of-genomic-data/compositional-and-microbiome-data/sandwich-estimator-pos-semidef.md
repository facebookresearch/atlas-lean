# The sandwich variance estimator is symmetric and positive semidefinite

For every design
matrix $X$, centered log counts $y$, bias $\theta^*$, coefficients $\beta^*$ and taxon $j$,
$\hat\Sigma_j^{\mathsf T}=\hat\Sigma_j$ and $v^{\mathsf T}\hat\Sigma_jv\ge0$ for every vector
$v$. No rank condition on $X$ is needed: when $X^{\mathsf T}X$ is singular, Mathlib's matrix
inverse is the zero matrix and the Lean value of $\hat\Sigma_j$ is $0$.
