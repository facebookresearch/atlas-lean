# The fixed point reached by the algorithm

If $X^{\mathsf T}X$ is invertible and there is
at least one taxon, then for centered log counts $y$ the preliminary estimators
$\theta^*=(I-P)\bar y$ and $\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)$ form a fixed
point of the alternating algorithm, where $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and
$\bar y_i=d^{-1}\sum_jy_{ij}$.
