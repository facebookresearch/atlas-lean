# Precise high-dimensional asymptotics of random-features ridge regression

In the proportional limit $N / d \to \psi_1$ and $n / d \to \psi_2$ on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$, the prediction risk of random-features ridge regression with a linear target converges in probability to an explicit limit, and in the ridgeless limit (taken after the proportional limit) the bias and variance coefficient functions of the risk diverge at $N = n$.

Consider random-features ridge regression on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$ with i.i.d. uniform covariates $x_i$ and $N$ i.i.d. uniform random weight vectors $\theta_1, \dots, \theta_N$ and a weakly differentiable activation $\sigma : \mathbb{R} \to \mathbb{R}$ with $|\sigma(u)|, |\sigma'(u)| \le c_0 e^{c_1 |u|}$ for some constants $c_0, c_1 < \infty$. Let $\mu_0 = \mathbb{E}[\sigma(G)]$, $\mu_1 = \mathbb{E}[G\sigma(G)]$ and $\mu_*^2 = \mathbb{E}[\sigma(G)^2] - \mu_0^2 - \mu_1^2$ for $G \sim \mathcal{N}(0, 1)$, and assume $\mu_0, \mu_1, \mu_* \ne 0$. Fit $y_i = f_d(x_i) + \varepsilon_i$ with a *linear* target $f_d(x) = \langle \beta_d, x \rangle$, $\|\beta_d\|_2^2 \to F_1^2$, and i.i.d. mean-zero noise of variance $\tau^2$ with finite fourth moment, with the covariates, the weight vectors and the errors mutually independent, by ridge regression with a fixed parameter $\lambda > 0$.

In the proportional asymptotic limit $n, d, N \to \infty$ with $N / d \to \psi_1 \in (0, \infty)$ and $n / d \to \psi_2 \in (0, \infty)$:

1. **Deterministic limit (Theorem 1, Eq. (5)).** The prediction risk converges in probability to $(F_1^2 + \tau^2)\, \mathscr{R}(\rho, \zeta, \psi_1, \psi_2, \lambda / \mu_*^2)$, where $\tau^2 > 0$, $\rho = F_1^2 / \tau^2$, $\zeta = \mu_1 / \mu_*$ and $\mathscr{R}$ is the explicit function of their Definition 1. This form does not cover $\tau^2 = 0$, where $\rho$ is undefined and the noiseless limit has to be stated separately.
2. **Interpolation peak and overparameterized descent (Eq. (28) and Proposition 5.1).** Assume $\zeta > 0$. In the ridgeless limit taken after the proportional limit, $\lim_{\lambda \to 0} \lim_{d \to \infty} \mathbb{E}[\text{risk}] = F_1^2\, B_{\mathrm{rless}}(\zeta, \psi_1, \psi_2) + \tau^2\, V_{\mathrm{rless}}(\zeta, \psi_1, \psi_2)$. The coefficient functions satisfy $B_{\mathrm{rless}}(\zeta, \psi_2, \psi_2) = V_{\mathrm{rless}}(\zeta, \psi_2, \psi_2) = \infty$ at the interpolation threshold $\psi_1 = \psi_2$ ($N = n$), and both are strictly decreasing in $\psi_1$ for $\psi_1 \ge \psi_2$. Hence the bias contribution diverges at $N = n$ when $F_1 > 0$ and the variance contribution when $\tau > 0$. The source treats the nonlinear-target case (a centred isotropic Gaussian process with further assumptions) separately and is not stated here.

## Depends on


- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Proportional-asymptotic double descent for isotropic ridgeless regression](asymptotic-double-descent-isotropic-linear.md)
- [Random-features ridge regression model in the proportional regime](../proportional-random-features-and-kernel-asymptotics/random-features-ridge-model.md)
- [Gaussian Hermite activation parameters for random features](../proportional-random-features-and-kernel-asymptotics/hermite-activation-decomposition-parameters.md)
- [Coupled Stieltjes fixed-point equations for random-features ridge regression](../proportional-random-features-and-kernel-asymptotics/stieltjes-self-consistent-equations-rf.md)
- [Ridgeless random-features bias and variance coefficients](ridgeless-rf-risk-coefficients.md)

## Proof depends on


- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Proportional-asymptotic double descent for isotropic ridgeless regression](asymptotic-double-descent-isotropic-linear.md)
- [Block-matrix linearization of the random-features ridge resolvent](../proportional-random-features-and-kernel-asymptotics/block-matrix-linearization-rf-resolvent.md)
- [Nuclear-norm stability of normalized resolvent traces](normalized-resolvent-trace-stability.md)
- [Scalar equation for the product of the random-features Stieltjes transforms](rf-block-trace-product-equation.md)
- [Denominator cancellation at the random-features interpolation threshold](rf-interpolation-pole-algebra.md)

## Expansion

1. **Block linearization and risk traces.** Use the linked block linearization for the symmetric $(N+n)\times(N+n)$ embedding. Establish the risk decomposition into the ridge traces, their identification with derivatives of the block log determinant at zero perturbation, and the passage to the limiting derivatives needed for prediction risk (Section 8, Propositions 8.1–8.4).

2. **Gaussian equivalence of random feature matrices.** Specify the spectral normalization and the ridge quadratic forms, and establish their asymptotic comparison for the spherical feature matrix and the surrogate $\mu_0\mathbf{1}_n\mathbf{1}_N^\top+\mu_1 X\Theta^\top/\sqrt d+\mu_*W$, where $\mathbf{1}_k$ is the length-$k$ vector of ones and $W$ is an independent $n\times N$ matrix of independent standard Gaussian entries. The trace bound is one ingredient in Lemma 10.14, which compares spherical and Gaussian rows while retaining the nonlinear activation. It does not justify replacing the nonlinear residual by independent Gaussian entries; Section 7 states a risk equivalence without presenting its proof.

3. **Fixed-point convergence and the ridgeless limit.** Prove convergence of the two partial traces to the selected analytic solution. Use the scalar product equation to select the nonpositive limiting root in Lemma 12.1, including at equal aspect ratios, and pass to the bias and variance ratios away from interpolation. At interpolation, turn the denominator zero and numerator noncancellation into positive divergence as regularization vanishes after the proportional limit. Above interpolation, establish strict decrease of both coefficients, including the comparison to the infinite endpoint value, as in Proposition 5.1.

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Theorem 1, Theorem 3 (Eq. (28)) and Proposition 5.1. <https://doi.org/10.1002/cpa.22008>
