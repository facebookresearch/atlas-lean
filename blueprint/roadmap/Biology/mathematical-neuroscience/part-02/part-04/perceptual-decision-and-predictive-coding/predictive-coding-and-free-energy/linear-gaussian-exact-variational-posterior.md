# Exactness of Gaussian variational free-energy minimization in linear-Gaussian models

For a linear-Gaussian hierarchical generative model, the Laplace variational free energy is exact and strictly convex, so its unique minimizer recovers the exact Bayesian posterior mean and covariance with zero Kullback–Leibler gap.

**Theorem.** In a hierarchical Gaussian generative model with linear top-down maps $g_\ell(x_\ell) = W_\ell x_\ell$ ($\ell = 1, \dots, L$) and symmetric positive definite precisions $\Pi_0, \dots, \Pi_L \succ 0$:

1. The log-joint density $\ln p(y, x)$ is an exact quadratic function of $x = (x_1, \dots, x_L)$ with constant negative definite Hessian $H \prec 0$ (independent of $x$ and $y$), so $F(\mathcal{N}(\mu, C), y) = F_{\mathrm{Lap}}(\mu, C; y)$ holds identically with zero remainder.
2. The unique minimizer $(\mu^*, C^*)$ of $F(\mathcal{N}(\mu, C), y)$ over $\mathbb{R}^d \times \mathrm{Sym}_d^+(\mathbb{R})$ equals the exact posterior mean $\mu^* = \mathbb{E}[x \mid y]$ and exact posterior covariance $C^* = (-H)^{-1} = \operatorname{Cov}(x \mid y)$, achieving $D_{\mathrm{KL}}(\mathcal{N}(\mu^*, C^*) \,\|\, p(\cdot \mid y)) = 0$ and $F(\mathcal{N}(\mu^*, C^*), y) = -\ln p(y)$.

**Derivation.** Because every layer residual $e_{\ell-1} = x_{\ell-1} - W_\ell x_\ell$ enters quadratically as $e_{\ell-1}^\top \Pi_{\ell-1} e_{\ell-1}$ and $(x_L - \mu_p)^\top \Pi_L (x_L - \mu_p)$ is quadratic in $x$, all third and higher derivatives vanish. Moreover, the quadratic form in $x$ vanishes only when $x_L = 0$ and recursively $x_{\ell-1} = W_\ell x_\ell = 0$, proving $-H \succ 0$. Hence the true posterior $p(x \mid y)$ is itself Gaussian $\mathcal{N}(\mu^*, (-H)^{-1})$, which lies inside the variational family and uniquely achieves the global minimum of free energy.

## Depends on

- [Laplace approximation to variational free energy and optimal posterior covariance](laplace-approximation-to-variational-free-energy.md)

## Proof depends on

- [Laplace approximation to variational free energy and optimal posterior covariance](laplace-approximation-to-variational-free-energy.md)

## Sources

- K. Friston, "A theory of cortical responses," *Philosophical Transactions of the Royal Society B* 360(1456) (2005), 815–836. <https://doi.org/10.1098/rstb.2005.1622>
- R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning," *Journal of Mathematical Psychology* 76 (2017), 198–211, §2–3. <https://doi.org/10.1016/j.jmp.2015.11.003>
