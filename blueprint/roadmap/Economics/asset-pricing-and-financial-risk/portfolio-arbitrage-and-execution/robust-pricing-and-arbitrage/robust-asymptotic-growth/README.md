# Robust asymptotic growth

This card is about maximizing the long-run growth rate of wealth uniformly over all drifts of a diffusion with known covariance, when the drift is unknown.

## Idea

The robust growth rate is the generalized principal eigenvalue of the generator $\frac12\sum c_{ij}\partial^2_{ij}$, and an optimal wealth process is $e^{\lambda^* t}\eta^*(X_t)$ for a positive eigenfunction $\eta^*$.The value is a saddle point: no strategy has a worst-case growth rate over the robust class above $\lambda^*$, because principal eigenpairs on bounded subdomains produce models in the class under which the corresponding wealth process is a numéraire, with growth rates decreasing to $\lambda^*$.

## Statements

- [Robust growth-optimal wealth and the min–max value](robust-growth-optimal-wealth-and-min-max-value.md)
- [Robust asymptotic growth problem](robust-asymptotic-growth-problem.md)
- [Tight models belong to the robust class](tight-models-belong-to-the-robust-class.md)
- [Almost sure version of the robust growth min–max](almost-sure-robust-growth-min-max.md)

## Sources

- C. Kardaras and S. Robertson, "Robust maximization of asymptotic growth", *The Annals of Applied Probability* 22(4):1576–1610, 2012, <https://doi.org/10.1214/11-AAP802>.
