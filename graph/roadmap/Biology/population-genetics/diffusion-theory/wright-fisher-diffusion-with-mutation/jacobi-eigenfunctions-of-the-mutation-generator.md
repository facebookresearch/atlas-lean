# Jacobi eigenfunctions of the Wright–Fisher generator with mutation

Let $\theta_1, \theta_2 > 0$, $\theta = \theta_1 + \theta_2$, and let $L = \frac12x(1 - x)\partial_x^2 + \frac12(\theta_1 - \theta x)\partial_x$ be the [neutral generator with two-way mutation](mutation-generator.md). Let $R_n = R_n^{(\theta_1, \theta_2)}$, $n \ge 0$, be the [orthonormal shifted Jacobi polynomials](../transition-densities-of-wright-fisher-diffusions/jacobi-and-gegenbauer-polynomials-on-0-1.md) for the stationary law $\mathrm{Beta}(\theta_1, \theta_2)$. Then each $R_n$ is an eigenfunction,

$$LR_n = -\lambda_nR_n, \qquad \lambda_n = \tfrac12n(n - 1 + \theta),$$

and the eigenvalues $0 = \lambda_0 < \lambda_1 < \lambda_2 < \cdots$ are distinct.

## Proof sketch

The eigenvalue equation is the Jacobi equation $x(1 - x)R_n'' + (\theta_1 - \theta x)R_n' = -n(n + \theta - 1)R_n$ divided by $2$; distinctness is $\lambda_n - \lambda_{n-1} = n - 1 + \theta/2 > 0$.

## Depends on

- [Wright–Fisher generator with two-way mutation](mutation-generator.md)
- [Orthonormal normalization of shifted Jacobi polynomials](../transition-densities-of-wright-fisher-diffusions/jacobi-and-gegenbauer-polynomials-on-0-1.md)

## Proof depends on

None.

## Sources

- R. C. Griffiths and D. Spanò, Diffusion processes and coalescent trees, in *Probability and Mathematical Genetics: Papers in Honour of Sir John Kingman*, Cambridge University Press (2010), Section 1, equations (1.1), (1.2) and (1.7): the eigenvalue equation in the form $LP_n = -\frac12n(n + \theta - 1)P_n$ for the orthonormal Jacobi polynomials on the Beta distribution. <https://arxiv.org/abs/1003.4650>
