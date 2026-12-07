# Robust extinction of patch populations

This page concerns a population spread over $n$ patches that are linked by dispersal, with density-dependent competition and correlated environmental noise. It asks whether extinction of such a system survives small constant changes of its growth rates, dispersal matrix and noise covariance.

**Setting.** A population lives on $n$ patches with abundances $\mathbf{X}(t)=(X_1(t),\dots,X_n(t))\in[0,\infty)^n$ solving

$$dX_i=\Big(X_i\big(a_i-b_i(X_i)\big)+\sum_{j=1}^n D_{ji}X_j\Big)dt+X_i\,dE_i,\qquad i=1,\dots,n,$$

where $a_i\in\mathbb{R}$ are per-capita growth rates, $b_i$ are locally Lipschitz intraspecific competition functions with $b_i(0)=0$, $D_{ij}\ge0$ ($j\ne i$) are dispersal rates with $D_{ii}=-\sum_{j\ne i}D_{ij}$, and $\mathbf{E}=\Gamma^\top\mathbf{B}$ is a Brownian motion with covariance $\Sigma=\Gamma^\top\Gamma$, where $\Gamma$ is an $n\times n$ matrix and $\mathbf{B}=(B_1,\dots,B_n)$ is a vector of independent standard Brownian motions. Assume: (i) competition dominates at large total abundance, i.e. there are $M_b,\gamma_b>0$ with $\sum_i x_i(b_i(x_i)-a_i)>\gamma_b\sum_i x_i$ whenever $\sum_i x_i\ge M_b$ (for example $b_i(x)=\kappa_i x$ with $\kappa_i>0$); (ii) $D$ is irreducible; (iii) $\Sigma$ is non-singular.

Let $\boldsymbol{\mathcal{X}}=(\mathcal{X}_1,\dots,\mathcal{X}_n)$ solve the linearized system with all $b_i\equiv0$,

$$d\mathcal{X}_i=\Big(\mathcal{X}_ia_i+\sum_{j=1}^n D_{ji}\mathcal{X}_j\Big)dt+\mathcal{X}_i\,dE_i.$$

Without competition, the patch proportions $\tilde{\mathbf{Y}}=\boldsymbol{\mathcal{X}}/\sum_i\mathcal{X}_i$ form an ergodic diffusion on the simplex $\Delta=\{\mathbf{y}\in[0,\infty)^n:\sum_iy_i=1\}$ with unique invariant law $\nu^*$. With $\mathbf{a}=(a_1,\dots,a_n)$, the stochastic growth rate is

$$r=\int_\Delta\Big(\mathbf{a}^\top\mathbf{y}-\tfrac12\,\mathbf{y}^\top\Sigma\,\mathbf{y}\Big)\,\nu^*(d\mathbf{y}),$$

the almost-sure Lyapunov exponent $\lim_{t\to\infty}t^{-1}\ln\sum_i\mathcal{X}_i(t)$ of the linearized system.

A patch goes extinct when its abundance tends to $0$ almost surely. A constant perturbation of $\mathbf{X}$ is the solution $\hat{\mathbf{X}}$ of the same system with $(\mathbf{a},D,\Gamma)$ replaced by constants $(\hat{\mathbf{a}},\hat D,\hat\Gamma)$, where $\hat D$ is a dispersal matrix and the noise covariance is $\hat\Sigma=\hat\Gamma^\top\hat\Gamma$. It is small when $\|\hat{\mathbf{a}}-\mathbf{a}\|$, $\|\hat D-D\|$ and $\|\hat\Sigma-\Sigma\|$ are less than some $\theta>0$.

**Theorem.** Suppose that $r<0$, so that every patch of $\mathbf{X}$ goes extinct. Then extinction is robust under small constant perturbations: there is $\theta>0$ such that, for every constant perturbation $\hat{\mathbf{X}}$ of $\mathbf{X}$ with $\|\hat{\mathbf{a}}-\mathbf{a}\|,\|\hat D-D\|,\|\hat\Sigma-\Sigma\|<\theta$, every patch of $\hat{\mathbf{X}}$ still goes extinct from every nonzero initial state.

## Sources

- Alexandru Hening, Dang H. Nguyen, George Yin, "Stochastic population growth in spatially heterogeneous environments: The density-dependent case", arXiv:1605.02027 (2016); Journal of Mathematical Biology 76 (2018): Appendix "Robustness of the model" (robust extinction under small constant perturbations). <https://doi.org/10.48550/arXiv.1605.02027> Published version: J. Math. Biol. (2018) 76: 697-754.
