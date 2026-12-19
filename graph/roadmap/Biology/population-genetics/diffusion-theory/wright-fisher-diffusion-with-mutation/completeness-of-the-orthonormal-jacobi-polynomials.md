# Completeness of the orthonormal Jacobi polynomials for the Beta law

Let $\theta_1, \theta_2 > 0$ and let $R_n = R_n^{(\theta_1, \theta_2)}$, $n \ge 0$, be the [orthonormal shifted Jacobi polynomials](../transition-densities-of-wright-fisher-diffusions/jacobi-and-gegenbauer-polynomials-on-0-1.md) for $\mathrm{Beta}(\theta_1, \theta_2)$, so that $\mathbb E[R_m(Y)R_n(Y)] = \delta_{mn}$ for $Y \sim \mathrm{Beta}(\theta_1, \theta_2)$. Then $(R_n)_{n \ge 0}$ is complete: it is an orthonormal basis of $L^2(\mathrm{Beta}(\theta_1, \theta_2))$, so every $f$ in that space satisfies $f = \sum_n\langle f, R_n\rangle R_n$ in $L^2$ and $\|f\|^2 = \sum_n\langle f, R_n\rangle^2$.

## Depends on

- [Orthonormal normalization of shifted Jacobi polynomials](../transition-densities-of-wright-fisher-diffusions/jacobi-and-gegenbauer-polynomials-on-0-1.md)

## Proof depends on

- [Weierstrass approximation theorem on the unit interval](../wright-fisher-semigroup-and-moment-duality/dense-polynomial-functions.md)

## Sources

- R. C. Griffiths and D. Spanò, Diffusion processes and coalescent trees, in *Probability and Mathematical Genetics: Papers in Honour of Sir John Kingman*, Cambridge University Press (2010), Section 2, around (2.15)–(2.16): in their Dirichlet construction, the two-type case is a complete orthonormal polynomial set on the Beta distribution. <https://arxiv.org/abs/1003.4650>
