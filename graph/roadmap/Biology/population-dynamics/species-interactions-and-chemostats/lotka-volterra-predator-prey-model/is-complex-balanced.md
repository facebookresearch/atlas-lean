# Complex-balanced state

For an E-graph `G` with vertex positions $y_i$, edge weights
$\kappa$ and $x \in \mathbb{R}^n$, `G.IsComplexBalanced κ x` holds when at every vertex $i$ the
outflow equals the inflow:
$\sum_{(i, j) \in E} \kappa_{ij} x^{y_i} = \sum_{(j, i) \in E} \kappa_{ji} x^{y_j}$, where
$x^y = \prod_k x_k^{y_k}$ is a product of real powers: $t^a = \exp(a \log t)$ for $t > 0$,
$0^0 = 1$, $0^a = 0$ for $a \ne 0$, and $(-t)^a = t^a \cos(a \pi)$ for $t > 0$.

## Sources

- introduced here, for the complex balanced steady states of D. Rojas La Luz, P. Y. Yu and G. Craciun, *Generalized Lotka–Volterra systems and complex balanced polyexponential systems*, SIAM Journal on Applied Mathematics 86 (2026) 371–388; numbering of arXiv:2412.13367 (the version read), Definition 4.3, Equation (12), which is stated there for positive edge weights and $x$ in the positive orthant.
