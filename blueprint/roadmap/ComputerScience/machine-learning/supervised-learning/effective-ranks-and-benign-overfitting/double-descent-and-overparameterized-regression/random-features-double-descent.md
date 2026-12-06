# Precise high-dimensional asymptotics of random-features ridge regression

In the proportional limit $N / d \to \psi_1$ and $n / d \to \psi_2$ on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$, random-features ridge regression converges in probability to an explicit risk exhibiting a double-descent peak at $N = n$.

Consider random-features ridge regression on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$ with i.i.d. uniform covariates $x_i$ and $N$ i.i.d. uniform random weight vectors $\theta_1, \dots, \theta_N$ and activation $\sigma : \mathbb{R} \to \mathbb{R}$ satisfying the weak differentiability and growth assumptions of Mei and Montanari (2022), fitting $y_i = f_d(x_i) + \varepsilon_i$ (where $f_d$ decomposes into a linear component of norm $F_1$ plus a nonlinear component of $L^2$ norm $F_*$, and $\varepsilon_i$ has variance $\tau^2$) via ridge parameter $\lambda > 0$.

In the proportional asymptotic limit $n, d, N \to \infty$ with $N / d \to \psi_1 \in (0, \infty)$ and $n / d \to \psi_2 \in (0, \infty)$:

1. **Deterministic limit (Theorem 1).** The test excess risk converges in probability to an explicit algebraic function $\mathscr{R}(\psi_1, \psi_2, \lambda)$ depending on $\sigma$ only through its Hermite coefficients $\mu_0, \mu_1$, and nonlinear remainder $\mu_*^2 = \mathbb{E}[\sigma(G)^2] - \mu_0^2 - \mu_1^2$.
2. **Interpolation peak and overparameterized descent (Proposition 5.1).** In the ridgeless limit $\lambda \downarrow 0$ (assuming $\mu_1, \mu_* > 0$), both bias and variance diverge at the interpolation threshold $\psi_1 = \psi_2$ ($N = n$) whenever $F_1^2 + F_*^2 + \tau^2 > 0$, the overparameterized risk is strictly decreasing in $\psi_1$ for all $\psi_1 > \psi_2$, and it approaches the limiting kernel ridge regression risk as $\psi_1 \to \infty$.

## Depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Proportional-asymptotic double descent for isotropic ridgeless regression](asymptotic-double-descent-isotropic-linear.md)

## Proof depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Proportional-asymptotic double descent for isotropic ridgeless regression](asymptotic-double-descent-isotropic-linear.md)

## Expansion

A complete expansion formalizes the Gaussian-equivalence and resolvent steps of Mei and Montanari (2022):

1. **Block-matrix linearization.** Embed the ridge bias and variance traces into the resolvent of a symmetric $(N + n) \times (N + n)$ block matrix.
2. **Gaussian equivalence of random feature matrices.** Show that the empirical spectral distribution and quadratic forms of $\sigma(X \Theta^\top / \sqrt{d})$ match those of the linearized Gaussian model $\mu_0 \mathbf{1}\mathbf{1}^\top + \mu_1 \tilde{X} + \mu_* Z$ (where $\tilde{X} = d^{-1/2} X \Theta^\top$) with independent Gaussian $Z$.
3. **Self-consistent fixed-point equations.** Solve the coupled polynomial equations for the block traces and take the $\lambda \downarrow 0$ limit to verify Proposition 5.1.

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Theorem 1 and Proposition 5.1. <https://doi.org/10.1002/cpa.22008>
