# Continuity of the patch stochastic growth rate

This page concerns the stochastic growth rate of a population spread over $n$ patches that are linked by dispersal and driven by correlated environmental noise. It asks how this rate varies when the growth rates, the dispersal matrix and the noise covariance change.

**Setting.** Let $\mathbf{a}=(a_1,\dots,a_n)\in\mathbb{R}^n$ be per-capita growth rates, let $D$ be a dispersal matrix, with dispersal rates $D_{ij}\ge0$ ($j\ne i$) and $D_{ii}=-\sum_{j\ne i}D_{ij}$, and let $\mathbf{E}=\Gamma^\top\mathbf{B}$ be a Brownian motion with covariance $\Sigma=\Gamma^\top\Gamma$, where $\Gamma$ is an $n\times n$ matrix and $\mathbf{B}=(B_1,\dots,B_n)$ is a vector of independent standard Brownian motions. Assume that $D$ is irreducible and that $\Sigma$ is non-singular. Let $\boldsymbol{\mathcal{X}}=(\mathcal{X}_1,\dots,\mathcal{X}_n)$ solve the competition-free (linearized) patch system

$$d\mathcal{X}_i=\Big(\mathcal{X}_ia_i+\sum_{j=1}^n D_{ji}\mathcal{X}_j\Big)dt+\mathcal{X}_i\,dE_i,\qquad i=1,\dots,n.$$

Without competition, the patch proportions $\tilde{\mathbf{Y}}=\boldsymbol{\mathcal{X}}/\sum_i\mathcal{X}_i$ form an ergodic diffusion on the simplex $\Delta=\{\mathbf{y}\in[0,\infty)^n:\sum_iy_i=1\}$ with unique invariant law $\nu^*$. The stochastic growth rate is

$$r=\int_\Delta\Big(\mathbf{a}^\top\mathbf{y}-\tfrac12\,\mathbf{y}^\top\Sigma\,\mathbf{y}\Big)\,\nu^*(d\mathbf{y}),$$

the almost-sure Lyapunov exponent $\lim_{t\to\infty}t^{-1}\ln\sum_i\mathcal{X}_i(t)$ of the linearized system. Both $\nu^*$ and $r$ are determined by $(\mathbf{a},D,\Sigma)$.

**Proposition.** On the set of growth-rate vectors $\mathbf{a}\in\mathbb{R}^n$, irreducible dispersal matrices $D$ and non-singular covariance matrices $\Sigma$, $r$ depends continuously on $(\mathbf{a},D,\Sigma)$.

## Sources

- Alexandru Hening, Dang H. Nguyen, George Yin, "Stochastic population growth in spatially heterogeneous environments: The density-dependent case", arXiv:1605.02027 (2016); Journal of Mathematical Biology 76 (2018): Appendix "Robustness of the model", Proposition p:cts_dep. <https://doi.org/10.48550/arXiv.1605.02027> Published version: J. Math. Biol. (2018) 76: 697-754.
