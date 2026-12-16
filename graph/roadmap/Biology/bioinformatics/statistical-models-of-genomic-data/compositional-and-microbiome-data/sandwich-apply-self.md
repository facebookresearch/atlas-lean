# Diagonal entries of the sandwich matrix

Entry $(k,k)$ of the sandwich matrix is
$\sum_iw_iB_{ki}^2$, where $B=(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ is computed with Mathlib's
matrix inverse, the zero matrix when $X^{\mathsf T}X$ is singular.
