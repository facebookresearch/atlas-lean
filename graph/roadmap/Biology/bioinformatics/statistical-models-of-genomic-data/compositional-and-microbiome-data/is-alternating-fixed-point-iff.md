# Characterization of the fixed points

Suppose there is at least one taxon. A pair
$(\theta^*,\beta^*)$ is a fixed point of the alternating algorithm for the design matrix $X$ and
centered log counts $y$ exactly when

$$(I-P)\theta^*=(I-P)\bar y\qquad\text{and}\qquad
\beta_j^*=(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta^*)\ \text{for every taxon }j,$$

where $P=X(X^{\mathsf T}X)^{-1}X^{\mathsf T}$ and $\bar y_i=d^{-1}\sum_jy_{ij}$. The first
condition involves only $(I-P)\theta^*$, and the second gives $\beta^*$ in terms of $\theta^*$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, equations (4) and (5).
