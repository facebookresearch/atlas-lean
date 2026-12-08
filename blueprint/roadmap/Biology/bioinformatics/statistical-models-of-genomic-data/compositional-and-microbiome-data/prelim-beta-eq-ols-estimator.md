# The preliminary coefficients are taxon-wise least-squares fits

If $X^{\mathsf T}X$ is
invertible, then for centered log counts $y$ and every taxon $j$ the preliminary coefficient
estimator $\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)$, with
$\theta^*=(I-P)\bar y$, equals $(X^{\mathsf T}X)^{-1}X^{\mathsf T}y_j$, because
$(X^{\mathsf T}X)^{-1}X^{\mathsf T}(I-P)=0$. Here $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and
$\bar y_i=d^{-1}\sum_jy_{ij}$.
