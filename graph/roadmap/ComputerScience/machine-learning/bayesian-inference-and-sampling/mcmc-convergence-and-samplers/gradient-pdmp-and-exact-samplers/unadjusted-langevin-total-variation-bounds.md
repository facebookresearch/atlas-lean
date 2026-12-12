# Durmus-Moulines nonasymptotic total-variation bounds for the unadjusted Langevin algorithm

For smooth strongly log-concave targets, the unadjusted Langevin algorithm satisfies explicit nonasymptotic total-variation bounds, reaching accuracy eps after a number of steps polynomial in dimension and one over eps.

**Theorem (Durmus–Moulines).** Let $\pi\propto e^{-U}$ on $\mathbb{R}^d$ with $\nabla U$ $L$-Lipschitz, $U$ convex with minimizer $x^\star$, and, for some $m>0$ and $M_s\ge0$, $\langle\nabla U(x)-\nabla U(y),x-y\rangle\ge m\|x-y\|^2$ whenever $\|x-y\|\ge M_s$. Let $(P_t)$ be the Langevin semigroup and $Q^p_\gamma$ denote $p$ steps of ULA $X_{k+1}=X_k-\gamma_{k+1}\nabla U(X_k)+\sqrt{2\gamma_{k+1}}Z_{k+1}$, with $Z_k$ i.i.d. $N(0,I_d)$ independent of $X_0$ and nonincreasing positive steps, $\gamma_1\le\bar\gamma<2m/L^2$, and $\Gamma_{n+1,p}=\sum_{k=n+1}^p\gamma_k$, $\Gamma_n=\Gamma_{1,n}$. Set $\omega(\epsilon,R)=R^2/(2\Phi^{-1}(1-\epsilon/2))^2$ with $\Phi$ the standard normal distribution function, $R_s=\max(1,M_s)$,

$$
\log\kappa=-\frac{m}{2}\log2\,\Bigl[\log\Bigl\{1+e^{m\,\omega(1/2,R_s)/4}(1+R_s)\Bigr\}+\log2\Bigr]^{-1},
$$

$\lambda=e^{-2m+\bar\gamma L^2}$, $c=2(d+mM_s^2)$, $F(\lambda,a,c,\gamma,w)=\lambda^aw+c(-\lambda^\gamma\log\lambda)^{-1}$ and $G(\lambda,c,\gamma,w)=w+c(-\lambda^\gamma\log\lambda)^{-1}$. Then for every initial law $\mu_0$ there is $C(\mu_0)\in[0,\infty]$ with $\|\mu_0P_t-\pi\|_{TV}\le C(\mu_0)\kappa^t$ for all $t\ge0$, and these constants satisfy $C(\delta_xQ^n_\gamma)\le6+2(d/m+M_s^2)^{1/2}+2F^{1/2}(\lambda,\Gamma_n,c,\gamma_1,\|x-x^\star\|^2)$, and for all $x\in\mathbb{R}^d$ and $0\le n<p$,

$$
\|\delta_xQ^p_\gamma-\pi\|_{TV}\le2^{-1/2}L\Bigl(\sum_{k=n}^{p-1}\Bigl\{\frac{\gamma_{k+1}^3}3A(\gamma,x)+d\,\gamma_{k+1}^2\Bigr\}\Bigr)^{1/2}+C(\delta_xQ^n_\gamma)\,\kappa^{\Gamma_{n+1,p}},
$$

where $A(\gamma,x)=\sup_{k\ge0}\int\|\nabla U(z)\|^2Q^k_\gamma(x,dz)\le L^2G(\lambda,c,\gamma_1,\|x-x^\star\|^2)$.

The first term compares the chain with the diffusion over the last $p-n$ steps via Girsanov's theorem and Pinsker's inequality; the second is the total-variation convergence of the diffusion started from the law of the chain after $n$ steps, and $\kappa$ depends only on $m$ and $M_s$. For fixed accuracy and $L,m,M_s$, with bounded initial distance, these displayed bounds suffice with $n=0$, $\gamma=c_1/(d\log d)$ and $p$ of order $d(\log d)^2$ for large $d$, choosing $c_1>0$ small and $p\gamma$ a sufficiently large multiple of $\log d$. The sharper choice $\gamma=c_0/d$ with small $c_0>0$ and $p$ of order $d\log d$ also suffices under the same assumptions. It does not follow from the displayed bounds, but from a [logarithmic Sobolev inequality](../../../../../Probability/concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md) for $\pi$ with a constant that does not depend on $d$, by the [relative-entropy bound for the algorithm](ula-kl-convergence-under-log-sobolev.md) and Pinsker's inequality.

## Expansion

Compare the ULA chain with the Langevin diffusion through Girsanov's theorem and Pinsker's inequality, which bounds the total variation between path laws on one step by terms of order $L(\gamma^{3/2}|\nabla U|+\sqrt d\,\gamma)$. Combine with exponential convergence of the diffusion in total variation and a bound on second moments of the chain. Optimize the step size for a target accuracy, and treat decreasing steps by a summation argument.

For steps of order $1/d$, put $V(y)=\sup_z\{U(z)+\langle\nabla U(z),y-z\rangle+\frac m2\|y-z\|^2\}$. Convexity and the monotonicity bound beyond distance $M_s$, integrated along the segment from $z$ to $y$, show that $U\le V\le U+mM_s^2/2$, and $V$ is $m$-strongly convex. The probability measure proportional to $e^{-V}$ therefore satisfies the logarithmic Sobolev inequality with constant $m$ (Bakry–Émery), and by bounded perturbation (Holley–Stroock) $\pi$ satisfies it with constant $me^{-mM_s^2/2}$. After its first step from $x$ the chain has the law $N(x-\gamma\nabla U(x),2\gamma I_d)$, and for $\gamma=c_0/d$ and bounded $\|x-x^\star\|$ its relative entropy with respect to $\pi$ is $O(d\log d)$. Apply the relative-entropy bound from that step on, with $c_0$ so small that its bias term, a multiple of $\gamma d$, is below the target accuracy.

## Depends on

- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)

## Proof depends on

- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)
- [Wasserstein convergence of Langevin Monte Carlo (Dalalyan)](../../langevin-monte-carlo/wasserstein-lmc-le.md)
- [Vempala-Wibisono theorem: convergence of the unadjusted Langevin algorithm under a log-Sobolev inequality](ula-kl-convergence-under-log-sobolev.md), for steps of order $1/d$

## Sources

- A. Durmus and É. Moulines, *Nonasymptotic convergence analysis for the unadjusted Langevin algorithm*, Annals of Applied Probability 27(3) (2017), 1551–1587, <https://doi.org/10.1214/16-AAP1238>.
