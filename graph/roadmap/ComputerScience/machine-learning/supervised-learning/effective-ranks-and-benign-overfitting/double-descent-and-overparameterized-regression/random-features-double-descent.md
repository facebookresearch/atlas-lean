# Precise high-dimensional asymptotics of random-features ridge regression

In the proportional limit $N / d \to \psi_1$ and $n / d \to \psi_2$ on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$, the prediction risk of random-features ridge regression with a linear target converges in probability to an explicit limit, and in the ridgeless limit (taken after the proportional limit) the bias and variance coefficient functions of the risk diverge at $N = n$.

Consider random-features ridge regression on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$ with i.i.d. uniform covariates $x_i$ and $N$ i.i.d. uniform random weight vectors $\theta_1, \dots, \theta_N$ and a weakly differentiable activation $\sigma : \mathbb{R} \to \mathbb{R}$ with $|\sigma(u)|, |\sigma'(u)| \le c_0 e^{c_1 |u|}$ for some constants $c_0, c_1 < \infty$. Let $\mu_0 = \mathbb{E}[\sigma(G)]$, $\mu_1 = \mathbb{E}[G\sigma(G)]$ and $\mu_*^2 = \mathbb{E}[\sigma(G)^2] - \mu_0^2 - \mu_1^2$ for $G \sim \mathcal{N}(0, 1)$, and assume $\mu_0, \mu_1, \mu_* \ne 0$. Fit $y_i = f_d(x_i) + \varepsilon_i$ with a *linear* target $f_d(x) = \langle \beta_d, x \rangle$, $\|\beta_d\|_2^2 \to F_1^2$, and i.i.d. mean-zero noise of variance $\tau^2$ with finite fourth moment, independent of the covariates,, by ridge regression with a fixed parameter $\lambda > 0$.

In the proportional asymptotic limit $n, d, N \to \infty$ with $N / d \to \psi_1 \in (0, \infty)$ and $n / d \to \psi_2 \in (0, \infty)$:

1. **Deterministic limit (Theorem 1, Eq. (5)).** The prediction risk converges in probability to $(F_1^2 + \tau^2)\, \mathscr{R}(\rho, \zeta, \psi_1, \psi_2, \lambda / \mu_*^2)$, where $\rho = F_1^2 / \tau^2$, $\zeta = \mu_1 / \mu_*$ and $\mathscr{R}$ is the explicit function of their Definition 1.
2. **Interpolation peak and overparameterized descent (Eq. (28) and Proposition 5.1).** Assume $\zeta > 0$. In the ridgeless limit taken after the proportional limit, $\lim_{\lambda \to 0} \lim_{d \to \infty} \mathbb{E}[\text{risk}] = F_1^2\, B_{\mathrm{rless}}(\zeta, \psi_1, \psi_2) + \tau^2\, V_{\mathrm{rless}}(\zeta, \psi_1, \psi_2)$. The coefficient functions satisfy $B_{\mathrm{rless}}(\zeta, \psi_2, \psi_2) = V_{\mathrm{rless}}(\zeta, \psi_2, \psi_2) = \infty$ at the interpolation threshold $\psi_1 = \psi_2$ ($N = n$), and both are strictly decreasing in $\psi_1$ for $\psi_1 \ge \psi_2$. Hence the bias contribution diverges at $N = n$ when $F_1 > 0$ and the variance contribution when $\tau > 0$. The source treats the nonlinear-target case (a centred isotropic Gaussian process with further assumptions) separately and is not stated here.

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

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Theorem 1, Theorem 3 (Eq. (28)) and Proposition 5.1. <https://doi.org/10.1002/cpa.22008>
