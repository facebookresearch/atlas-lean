# Anderson–Craciun–Gopalkrishnan–Wiuf Non-Equilibrium Potential Lyapunov Theorem

Whenever the volume-scaled logarithm of the stationary distribution of a stochastic mass-action model converges in a sufficiently regular way, its limit, the non-equilibrium potential, is a Lyapunov function for the deterministic mass-action system, even without complex balance.

Let a mass-action network have reactions $y_k\to y'_k$ $(k=1,\dots,r)$ with rate constants $\kappa_k>0$ and reaction vectors $\zeta_k=y'_k-y_k$, so that $f(x)=\sum_k\kappa_kx^{y_k}\zeta_k$. For $V>0$ consider the classically scaled Markov chain on $\mathbb{Z}^n_{\ge 0}$ jumping from $z$ to $z+\zeta_k$ with rate $\lambda^{V}_k(z)=\kappa_kV^{1-|y_k|}\prod_i z_i!/(z_i-y_{k,i})!$ for $z\ge y_k$ and $0$ otherwise, where $|y_k|=\sum_iy_{k,i}$. Let $U\subseteq\mathbb{R}^n_{>0}$ be open and let $\pi_V$ be stationary measures of these chains, that is, $\sum_k\lambda^{V}_k(z-\zeta_k)\pi_V(z-\zeta_k)=\pi_V(z)\sum_k\lambda^{V}_k(z)$, with $\pi_V(Vx)>0$ for $x\in U\cap V^{-1}\mathbb{Z}^n$.

**Theorem.** Suppose there is a $C^1$ function $\mathcal{V}:U\to\mathbb{R}$ such that for every compact $K\subset U$ and every $k$

$$
\lim_{V\to\infty}\ \sup_{x\in K\cap V^{-1}\mathbb{Z}^n}\Bigl|\ln\pi_V(Vx-\zeta_k)-\ln\pi_V(Vx)-\nabla\mathcal{V}(x)\cdot\zeta_k\Bigr|=0 .
$$

Then $\mathcal{V}$ satisfies, for every $x\in U$, the stationary Hamilton–Jacobi equation and the dissipation inequality

$$
\sum_{k=1}^{r}\kappa_kx^{y_k}\bigl(e^{\nabla\mathcal{V}(x)\cdot\zeta_k}-1\bigr)=0,\qquad\nabla\mathcal{V}(x)\cdot f(x)\le 0,
$$

with equality in the inequality if and only if $\nabla\mathcal{V}(x)\cdot\zeta_k=0$ for every $k$. Hence $\mathcal{V}$ is nonincreasing along solutions of $\dot x=f(x)$ while they remain in $U$. In particular, if the network is complex balanced with positive complex-balanced equilibrium $c$, then $\pi_V(z)=\prod_i e^{-Vc_i}(Vc_i)^{z_i}/z_i!$ is stationary, the hypothesis holds on $U=\mathbb{R}^n_{>0}$, and $-\frac{1}{V}\ln\pi_V(Vx)\to\mathcal{V}(x)=\sum_i\bigl(x_i(\ln x_i-\ln c_i-1)+c_i\bigr)$ uniformly on compact subsets of $\mathbb{R}^n_{>0}$, so the Horn–Jackson function is the non-equilibrium potential.

## Context

The theorem gives a general mechanism for producing Lyapunov functions of deterministic chemical kinetics from the stochastic model, recovering the classical free-energy function for complex-balanced networks and yielding new Lyapunov functions for networks outside the reach of deficiency theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

Divide the stationarity equation at $z=Vx$ by $V\pi_V(Vx)$: the scaled rates $\lambda^{V}_k(Vx)/V$ and $\lambda^{V}_k(Vx-\zeta_k)/V$ converge to $\kappa_kx^{y_k}$ uniformly on compacts, and the ratios $\pi_V(Vx-\zeta_k)/\pi_V(Vx)$ converge to $e^{\nabla\mathcal{V}(x)\cdot\zeta_k}$ by hypothesis, which gives the Hamilton–Jacobi equation in the limit. The inequality $a\le e^{a}-1$, with equality only at $a=0$, applied termwise with the positive weights $\kappa_kx^{y_k}$, gives $\nabla\mathcal{V}\cdot f\le\sum_k\kappa_kx^{y_k}(e^{\nabla\mathcal{V}\cdot\zeta_k}-1)=0$ and the equality case. Needed sub-lemmas: uniform convergence of falling-factorial rates under classical scaling, passage to the limit in the master equation on lattice points of compact sets, and the elementary convexity inequality for the exponential; for the complex-balanced instance, the Anderson–Craciun–Kurtz product-form identity under classical scaling and a uniform Stirling estimate.

## Sources

- D. F. Anderson, G. Craciun, M. Gopalkrishnan and C. Wiuf, Lyapunov functions, stationary distributions, and non-equilibrium potential for reaction networks, Bull. Math. Biol. 77 (2015) 1744–1767, [doi:10.1007/s11538-015-0102-8](https://doi.org/10.1007/s11538-015-0102-8)
