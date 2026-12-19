# Durmus-Moulines nonasymptotic total-variation bounds for the unadjusted Langevin algorithm

For smooth strongly log-concave targets, the unadjusted Langevin algorithm satisfies explicit nonasymptotic total-variation bounds, reaching accuracy eps after a number of steps polynomial in dimension and one over eps.

**Theorem (Durmus–Moulines).** Let $\pi\propto e^{-U}$ on $\mathbb{R}^d$ with $\nabla U$ $L$-Lipschitz, $U$ convex with minimizer $x^\star$, and, for some $m>0$ and $M_s\ge0$, $\langle\nabla U(x)-\nabla U(y),x-y\rangle\ge m\|x-y\|^2$ whenever $\|x-y\|\ge M_s$. Let $(P_t)$ be the Langevin semigroup and $Q^p_\gamma$ denote $p$ steps of ULA $X_{k+1}=X_k-\gamma_{k+1}\nabla U(X_k)+\sqrt{2\gamma_{k+1}}Z_{k+1}$ with nonincreasing positive steps, $\gamma_1\le\bar\gamma<2m/L^2$, and $\Gamma_{n+1,p}=\sum_{k=n+1}^p\gamma_k$, $\Gamma_n=\Gamma_{1,n}$. Set $\omega(\epsilon,R)=R^2/(2\Phi^{-1}(1-\epsilon/2))^2$ with $\Phi$ the standard normal distribution function, $R_s=\max(1,M_s)$,

$$
\log\kappa=-\frac{m}{2}\log2\,\Bigl[\log\Bigl\{1+e^{m\,\omega(1/2,R_s)/4}(1+R_s)\Bigr\}+\log2\Bigr]^{-1},
$$

$\lambda=e^{-2m+\bar\gamma L^2}$, $c=2(d+mM_s^2)$, $F(\lambda,a,c,\gamma,w)=\lambda^aw+c(-\lambda^\gamma\log\lambda)^{-1}$ and $G(\lambda,c,\gamma,w)=w+c(-\lambda^\gamma\log\lambda)^{-1}$. Then for every initial law $\mu_0$ there is $C(\mu_0)\in[0,\infty]$ with $\|\mu_0P_t-\pi\|_{TV}\le C(\mu_0)\kappa^t$ for all $t\ge0$, and these constants satisfy $C(\delta_xQ^n_\gamma)\le6+2(d/m+M_s^2)^{1/2}+2F^{1/2}(\lambda,\Gamma_n,c,\gamma_1,\|x-x^\star\|^2)$, and for all $x\in\mathbb{R}^d$ and $0\le n<p$,

$$
\|\delta_xQ^p_\gamma-\pi\|_{TV}\le2^{-1/2}L\Bigl(\sum_{k=n}^{p-1}\Bigl\{\frac{\gamma_{k+1}^3}3A(\gamma,x)+d\,\gamma_{k+1}^2\Bigr\}\Bigr)^{1/2}+C(\delta_xQ^n_\gamma)\,\kappa^{\Gamma_{n+1,p}},
$$

where $A(\gamma,x)=\sup_{k\ge0}\int\|\nabla U(z)\|^2Q^k_\gamma(x,dz)\le L^2G(\lambda,c,\gamma_1,\|x-x^\star\|^2)$.

The first term compares the chain with the diffusion over the last $p-n$ steps via Girsanov's theorem and Pinsker's inequality; the second is the total-variation convergence of the diffusion started from the law of the chain after $n$ steps, and $\kappa$ depends only on $m$ and $M_s$. For constant steps the source tabulates the resulting choices giving $\|\delta_xQ^p_\gamma-\pi\|_{TV}\le\varepsilon$: $\gamma$ of order $d^{-1}$ and $p$ of order $d\log d$ in the dimension, for fixed $L$, $m$, $M_s$, accuracy and starting point.

## Expansion

Compare the ULA chain with the Langevin diffusion through Girsanov's theorem and Pinsker's inequality, which bounds the total variation between path laws on one step by $O(L\sqrt{\gamma^3}\,|\nabla U|)$ terms. Combine with exponential convergence of the diffusion in total variation and a bound on second moments of the chain. Optimize the step size for a target accuracy, and treat decreasing steps by a summation argument.

## Depends on

- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)

## Proof depends on

- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)
- [Wasserstein convergence of Langevin Monte Carlo (Dalalyan)](../../langevin-monte-carlo/wasserstein-lmc-le.md)

## Sources

- A. Durmus and É. Moulines, *Nonasymptotic convergence analysis for the unadjusted Langevin algorithm*, Annals of Applied Probability 27(3) (2017), 1551–1587, <https://doi.org/10.1214/16-AAP1238>.
