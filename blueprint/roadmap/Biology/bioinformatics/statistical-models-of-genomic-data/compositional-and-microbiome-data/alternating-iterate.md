# Iterates of the alternating algorithm

Step $0$ is the initialization $\theta=0$,
$\beta_j=(X^{\mathsf T}X)^{-1}X^{\mathsf T}y_j$; step $t+1$ applies the θ-update
$\theta\leftarrow d^{-1}\sum_j(y_j-X\beta_j)$ to the coefficients of step $t$ and then the
β-update $\beta_j\leftarrow(X^{\mathsf T}X)^{-1}X^{\mathsf T}(y_j-\theta)$ to the new $\theta$.

## Sources

- Lin and Peddada, *Nature Methods* 21 (2024), Methods, Algorithm 1.
