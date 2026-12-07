# Robust persistence of patch populations

This page concerns a population spread over $n$ patches that are linked by dispersal, with density-dependent competition and correlated environmental noise. It asks whether persistence of such a system survives small, possibly density-dependent, changes of its growth rates, dispersal matrix and noise covariance.

**Setting.** A population lives on $n$ patches with abundances $\mathbf{X}(t)=(X_1(t),\dots,X_n(t))\in[0,\infty)^n$ solving

$$dX_i=\Big(X_i\big(a_i-b_i(X_i)\big)+\sum_{j=1}^n D_{ji}X_j\Big)dt+X_i\,dE_i,\qquad i=1,\dots,n,$$

where $a_i\in\mathbb{R}$ are per-capita growth rates, $b_i$ are locally Lipschitz intraspecific competition functions with $b_i(0)=0$, $D_{ij}\ge0$ ($j\ne i$) are dispersal rates with $D_{ii}=-\sum_{j\ne i}D_{ij}$, and $\mathbf{E}=\Gamma^\top\mathbf{B}$ is a Brownian motion with covariance $\Sigma=\Gamma^\top\Gamma$, where $\Gamma$ is an $n\times n$ matrix and $\mathbf{B}=(B_1,\dots,B_n)$ is a vector of independent standard Brownian motions. Assume: (i) competition dominates at large total abundance, i.e. there are $M_b,\gamma_b>0$ with $\sum_i x_i(b_i(x_i)-a_i)>\gamma_b\sum_i x_i$ whenever $\sum_i x_i\ge M_b$ (for example $b_i(x)=\kappa_i x$ with $\kappa_i>0$); (ii) $D$ is irreducible; (iii) $\Sigma$ is non-singular.

Let $\boldsymbol{\mathcal{X}}=(\mathcal{X}_1,\dots,\mathcal{X}_n)$ solve the linearized system with all $b_i\equiv0$,

$$d\mathcal{X}_i=\Big(\mathcal{X}_ia_i+\sum_{j=1}^n D_{ji}\mathcal{X}_j\Big)dt+\mathcal{X}_i\,dE_i.$$

Without competition, the patch proportions $\tilde{\mathbf{Y}}=\boldsymbol{\mathcal{X}}/\sum_i\mathcal{X}_i$ form an ergodic diffusion on the simplex $\Delta=\{\mathbf{y}\in[0,\infty)^n:\sum_iy_i=1\}$ with unique invariant law $\nu^*$. With $\mathbf{a}=(a_1,\dots,a_n)$, the stochastic growth rate is

$$r=\int_\Delta\Big(\mathbf{a}^\top\mathbf{y}-\tfrac12\,\mathbf{y}^\top\Sigma\,\mathbf{y}\Big)\,\nu^*(d\mathbf{y}),$$

the almost-sure Lyapunov exponent $\lim_{t\to\infty}t^{-1}\ln\sum_i\mathcal{X}_i(t)$ of the linearized system.

For $\eta>0$ let $S_\eta=\{\mathbf{x}\in(0,\infty)^n: x_i\le\eta\text{ for some }i\}$. For a process $\mathbf{Z}$ started at $\mathbf{x}$, let $\Pi^{(\mathbf{x})}_t(\cdot)=t^{-1}\int_0^t\mathbf{1}_{\{\mathbf{Z}^{\mathbf{x}}(u)\in\cdot\}}\,du$ be its normalized occupation measure, so that $\Pi^{(\mathbf{x})}_t(S_\eta)$ is the fraction of $[0,t]$ during which some patch has abundance at most $\eta$. The process is (stochastically) persistent if for every $\varepsilon>0$ there is $\eta>0$ with $\limsup_{t\to\infty}\Pi^{(\mathbf{x})}_t(S_\eta)<\varepsilon$ almost surely for every $\mathbf{x}\in(0,\infty)^n$. A persistent system here is one that meets assumptions (i)-(iii) with $r>0$.

A perturbation of $\mathbf{X}$ is a process $\hat{\mathbf{X}}$ solving a system of the same form,

$$d\hat X_i=\Big(\hat X_i\big(\hat a_i-\hat b_i(\hat{\mathbf{X}})\big)+\sum_{j=1}^n \hat D_{ji}(\hat{\mathbf{X}})\hat X_j\Big)dt+\hat X_i\,d\hat E_i,\qquad d\hat{\mathbf{E}}=\hat\Gamma^\top(\hat{\mathbf{X}})\,d\mathbf{B},$$

whose growth rates, competition terms, dispersal matrix $\hat D(\mathbf{x})$ and noise matrix $\hat\Gamma(\mathbf{x})$, with noise covariance $\hat\Sigma(\mathbf{x})=\hat\Gamma(\mathbf{x})^\top\hat\Gamma(\mathbf{x})$, may depend on the state $\mathbf{x}$. For $\theta>0$ it is a $\theta$-perturbation when these coefficients differ from $a_i$, $b_i(x_i)$, $D$ and $\Gamma$ by less than $\theta$, uniformly over $\mathbf{x}\in(0,\infty)^n$.

**Theorem.** Suppose that $r>0$. Then persistence is robust: sufficiently small, possibly density-dependent, perturbations of the growth rates, dispersal matrix and noise covariance keep a persistent system persistent. That is, there is $\theta>0$ such that every $\theta$-perturbation $\hat{\mathbf{X}}$ of $\mathbf{X}$ is persistent.

## Sources

- Alexandru Hening, Dang H. Nguyen, George Yin, "Stochastic population growth in spatially heterogeneous environments: The density-dependent case", arXiv:1605.02027 (2016); Journal of Mathematical Biology 76 (2018): Appendix "Robustness of the model", Theorem probust2. <https://doi.org/10.48550/arXiv.1605.02027> Published version: J. Math. Biol. (2018) 76: 697-754.
