# The sandwich matrix is positive semidefinite

**The sandwich matrix is positive semidefinite** when every weight $w_i$ is nonnegative:
it is symmetric and $v^{\mathsf T}\bigl((X^{\mathsf T}X)^{-1}(\sum_iw_ix_ix_i^{\mathsf T})
(X^{\mathsf T}X)^{-1}\bigr)v\ge0$ for every vector $v$. No rank condition on $X$ is needed: when
$X^{\mathsf T}X$ is singular, Mathlib's matrix inverse is the zero matrix and the Lean value of
the sandwich matrix is $0$.
