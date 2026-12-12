# The algorithm stops after one update

If $X^{\mathsf T}X$ is invertible and there is at
least one taxon, every iterate after the initialization of the alternating algorithm, started at
$\theta=0$ and $\beta_j=(X^{\mathsf T}X)^{-1}X^{\mathsf T}y_j$, equals the preliminary estimators

$$\theta^*=(I-P)\bar y,\qquad\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*),$$

with $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar y_i=d^{-1}\sum_jy_{ij}$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1 and equation (4).
