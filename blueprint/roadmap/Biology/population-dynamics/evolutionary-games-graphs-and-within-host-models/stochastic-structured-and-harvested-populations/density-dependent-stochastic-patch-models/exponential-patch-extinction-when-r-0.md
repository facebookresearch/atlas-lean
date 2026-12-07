# Exponential patch extinction when r < 0

This page concerns a population spread over $n$ patches that are linked by dispersal, with density-dependent competition and correlated environmental noise. It asks how the abundance of each patch behaves in the long run when the stochastic growth rate of the competition-free system is negative.

**Setting.** A population lives on $n$ patches with abundances $\mathbf{X}(t)=(X_1(t),\dots,X_n(t))\in[0,\infty)^n$ solving

$$dX_i=\Big(X_i\big(a_i-b_i(X_i)\big)+\sum_{j=1}^n D_{ji}X_j\Big)dt+X_i\,dE_i,\qquad i=1,\dots,n,$$

where $a_i\in\mathbb{R}$ are per-capita growth rates, $b_i$ are locally Lipschitz intraspecific competition functions with $b_i(0)=0$, $D_{ij}\ge0$ ($j\ne i$) are dispersal rates with $D_{ii}=-\sum_{j\ne i}D_{ij}$, and $\mathbf{E}=\Gamma^\top\mathbf{B}$ is a Brownian motion with covariance $\Sigma=\Gamma^\top\Gamma$, where $\Gamma$ is an $n\times n$ matrix and $\mathbf{B}=(B_1,\dots,B_n)$ is a vector of independent standard Brownian motions. Assume: (i) competition dominates at large total abundance, i.e. there are $M_b,\gamma_b>0$ with $\sum_i x_i(b_i(x_i)-a_i)>\gamma_b\sum_i x_i$ whenever $\sum_i x_i\ge M_b$ (for example $b_i(x)=\kappa_i x$ with $\kappa_i>0$); (ii) $D$ is irreducible; (iii) $\Sigma$ is non-singular. Write $X_i(t)$ for the solution started at $\mathbf{X}(0)=\mathbf{x}$.

Let $\boldsymbol{\mathcal{X}}=(\mathcal{X}_1,\dots,\mathcal{X}_n)$ solve the linearized system with all $b_i\equiv0$,

$$d\mathcal{X}_i=\Big(\mathcal{X}_ia_i+\sum_{j=1}^n D_{ji}\mathcal{X}_j\Big)dt+\mathcal{X}_i\,dE_i.$$

Without competition, the patch proportions $\tilde{\mathbf{Y}}=\boldsymbol{\mathcal{X}}/\sum_i\mathcal{X}_i$ form an ergodic diffusion on the simplex $\Delta=\{\mathbf{y}\in[0,\infty)^n:\sum_iy_i=1\}$ with unique invariant law $\nu^*$. With $\mathbf{a}=(a_1,\dots,a_n)$, the stochastic growth rate is

$$r=\int_\Delta\Big(\mathbf{a}^\top\mathbf{y}-\tfrac12\,\mathbf{y}^\top\Sigma\,\mathbf{y}\Big)\,\nu^*(d\mathbf{y}),$$

the almost-sure Lyapunov exponent $\lim_{t\to\infty}t^{-1}\ln\sum_i\mathcal{X}_i(t)$ of the linearized system.

**Theorem.** If $r<0$, then for every patch $i$ and every nonzero initial state $\mathbf{x}\in[0,\infty)^n\setminus\{\mathbf{0}\}$, $\lim_{t\to\infty}t^{-1}\ln X_i(t)=r$ almost surely, so every patch goes extinct exponentially fast.

## Expansion

The source's Theorem 2.2 is printed for every $\mathbf{x}\in\mathbb{R}^n_+$, but from $\mathbf{x}=\mathbf{0}$ the solution stays at $\mathbf{0}$ and $\ln X_i$ is undefined; from a nonzero state, irreducible dispersal makes every coordinate positive at all positive times.

Writing $S=\sum_i X_i$ and $\mathbf{Y}=\mathbf{X}/S$ splits the system into total abundance and spatial distribution. Near $S=0$ the competition terms vanish, so $\mathbf{Y}$ behaves like the competition-free proportion process $\tilde{\mathbf{Y}}$, and Itô's formula gives $d\ln S\approx(\mathbf{a}^\top\mathbf{Y}-\tfrac12\mathbf{Y}^\top\Sigma\mathbf{Y})dt+\mathbf{Y}^\top d\mathbf{E}$; averaging against $\nu^*$ shows that $\ln S$ drifts at rate $r$ when small. If $r<0$, comparison with the linear system (the drift is cooperative) forces every coordinate to decay at rate $r$. This generalizes and extends the density-independent analysis of Evans and coauthors and resolves one of their conjectures.

## Sources

- Alexandru Hening, Dang H. Nguyen, George Yin, "Stochastic population growth in spatially heterogeneous environments: The density-dependent case", arXiv:1605.02027 (2016); Journal of Mathematical Biology 76 (2018): Section 2, Theorem 2.2 (extinction theorem). <https://doi.org/10.48550/arXiv.1605.02027> Published version: J. Math. Biol. (2018) 76: 697-754.
