# Persistence of patch populations when r > 0

This page concerns a population spread over $n$ patches that are linked by dispersal, with density-dependent competition and correlated environmental noise. It asks how the patch abundances behave in the long run when the stochastic growth rate of the competition-free system is positive.

**Setting.** A population lives on $n$ patches with abundances $\mathbf{X}(t)=(X_1(t),\dots,X_n(t))\in[0,\infty)^n$ solving

$$dX_i=\Big(X_i\big(a_i-b_i(X_i)\big)+\sum_{j=1}^n D_{ji}X_j\Big)dt+X_i\,dE_i,\qquad i=1,\dots,n,$$

where $a_i\in\mathbb{R}$ are per-capita growth rates, $b_i$ are locally Lipschitz intraspecific competition functions with $b_i(0)=0$, $D_{ij}\ge0$ ($j\ne i$) are dispersal rates with $D_{ii}=-\sum_{j\ne i}D_{ij}$, and $\mathbf{E}=\Gamma^\top\mathbf{B}$ is a Brownian motion with covariance $\Sigma=\Gamma^\top\Gamma$, where $\Gamma$ is an $n\times n$ matrix and $\mathbf{B}=(B_1,\dots,B_n)$ is a vector of independent standard Brownian motions. Assume: (i) competition dominates at large total abundance, i.e. there are $M_b,\gamma_b>0$ with $\sum_i x_i(b_i(x_i)-a_i)>\gamma_b\sum_i x_i$ whenever $\sum_i x_i\ge M_b$ (for example $b_i(x)=\kappa_i x$ with $\kappa_i>0$); (ii) $D$ is irreducible; (iii) $\Sigma$ is non-singular.

Let $\boldsymbol{\mathcal{X}}=(\mathcal{X}_1,\dots,\mathcal{X}_n)$ solve the linearized system with all $b_i\equiv0$,

$$d\mathcal{X}_i=\Big(\mathcal{X}_ia_i+\sum_{j=1}^n D_{ji}\mathcal{X}_j\Big)dt+\mathcal{X}_i\,dE_i.$$

Without competition, the patch proportions $\tilde{\mathbf{Y}}=\boldsymbol{\mathcal{X}}/\sum_i\mathcal{X}_i$ form an ergodic diffusion on the simplex $\Delta=\{\mathbf{y}\in[0,\infty)^n:\sum_iy_i=1\}$ with unique invariant law $\nu^*$. With $\mathbf{a}=(a_1,\dots,a_n)$, the stochastic growth rate is

$$r=\int_\Delta\Big(\mathbf{a}^\top\mathbf{y}-\tfrac12\,\mathbf{y}^\top\Sigma\,\mathbf{y}\Big)\,\nu^*(d\mathbf{y}),$$

the almost-sure Lyapunov exponent $\lim_{t\to\infty}t^{-1}\ln\sum_i\mathcal{X}_i(t)$ of the linearized system.

Write $P(t,\mathbf{x},\cdot)$ for the transition probability of $\mathbf{X}$ started at $\mathbf{X}(0)=\mathbf{x}$, and $\|\cdot\|_{TV}$ for the total variation norm. A function $f$ is $\pi$-integrable if $\int|f|\,d\pi<\infty$, and its $\pi$-mean is $\int f\,d\pi$. For $\eta>0$ let $S_\eta=\{\mathbf{x}\in(0,\infty)^n: x_i\le\eta\text{ for some }i\}$, and let $\Pi^{(\mathbf{x})}_t(\cdot)=t^{-1}\int_0^t\mathbf{1}_{\{\mathbf{X}^{\mathbf{x}}(u)\in\cdot\}}\,du$ be the normalized occupation measure, so that $\Pi^{(\mathbf{x})}_t(S_\eta)$ is the fraction of $[0,t]$ during which some patch has abundance at most $\eta$. The population is stochastically persistent if for every $\varepsilon>0$ there is $\eta>0$ with $\limsup_{t\to\infty}\Pi^{(\mathbf{x})}_t(S_\eta)<\varepsilon$ almost surely for every $\mathbf{x}\in(0,\infty)^n$.

**Theorem.** If $r>0$, $\mathbf{X}$ has a unique invariant probability measure $\pi$ on $(0,\infty)^n$, absolutely continuous with respect to Lebesgue measure; for every $q>0$ and every $\mathbf{x}\in(0,\infty)^n$, $t^{q}\,\|P(t,\mathbf{x},\cdot)-\pi\|_{TV}\to0$; and time averages of $\pi$-integrable functions converge almost surely to their $\pi$-means from every nonzero initial state. In particular the population is stochastically persistent.

## Expansion

Writing $S=\sum_i X_i$ and $\mathbf{Y}=\mathbf{X}/S$ splits the system into total abundance and spatial distribution. Near $S=0$ the competition terms vanish, so $\mathbf{Y}$ behaves like the competition-free proportion process $\tilde{\mathbf{Y}}$, and Itô's formula gives $d\ln S\approx(\mathbf{a}^\top\mathbf{Y}-\tfrac12\mathbf{Y}^\top\Sigma\mathbf{Y})dt+\mathbf{Y}^\top d\mathbf{E}$; averaging against $\nu^*$ shows that $\ln S$ drifts at rate $r$ when small. If $r>0$, a Lyapunov function of the form $S^{-\theta}$ times a correction decreases on average near the boundary, while assumption (i) gives confinement at infinity; together with irreducibility and non-degenerate noise this yields positive Harris recurrence with polynomial convergence rates. This generalizes and extends the density-independent analysis of Evans and coauthors and resolves one of their conjectures.

## Sources

- Alexandru Hening, Dang H. Nguyen, George Yin, "Stochastic population growth in spatially heterogeneous environments: The density-dependent case", arXiv:1605.02027 (2016); Journal of Mathematical Biology 76 (2018): Section 2, Theorem t:survival (persistence theorem). <https://doi.org/10.48550/arXiv.1605.02027> Published version: J. Math. Biol. (2018) 76: 697-754.
