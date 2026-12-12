# Kusuoka Representation of Law-Invariant Coherent Risk Measures

Let $(\Omega,\mathcal{F},P)$ be a measurably atomless probability space (every measurable set of positive probability contains a measurable subset of strictly smaller positive probability). A convex risk measure $\rho$ on $L^\infty(\Omega,\mathcal{F},P)$ is coherent if it is also positively homogeneous, $\rho(\lambda X)=\lambda\rho(X)$ for $\lambda\ge 0$, and it is law-invariant if $\rho(X)=\rho(Y)$ whenever $X$ and $Y$ have the same distribution under $P$. For $\lambda\in(0,1]$ the Average Value at Risk at level $\lambda$ is

$$
\mathrm{AV@R}_\lambda(X)=\frac{1}{\lambda}\int_0^\lambda \mathrm{V@R}_\gamma(X)\,d\gamma,\qquad \mathrm{V@R}_\gamma(X)=-q_X^+(\gamma),
$$

where $q_X^+$ is the upper quantile function of $X$. At the endpoint set $\mathrm{AV@R}_0(X):=-\operatorname{ess\,inf}X$, which is the limit of $\mathrm{AV@R}_\lambda(X)$ as $\lambda\downarrow 0$.

**Theorem (Kusuoka, 2001).** A map $\rho\colon L^\infty(\Omega,\mathcal{F},P)\to\mathbb{R}$ is a law-invariant coherent risk measure with the Fatou property if and only if there is a nonempty set $\mathcal{M}$ of probability measures on $(0,1]$ such that

$$
\rho(X)=\sup_{\mu\in\mathcal{M}}\int_{(0,1]}\mathrm{AV@R}_\lambda(X)\,\mu(d\lambda),\qquad X\in L^\infty(\Omega,\mathcal{F},P).
$$

A law-invariant coherent risk measure with the Fatou property is moreover comonotonic, meaning $\rho(X+Y)=\rho(X)+\rho(Y)$ whenever $X$ and $Y$ are comonotone, if and only if there is a single probability measure $\mu$ on $[0,1]$ such that $\rho(X)=\int_{[0,1]}\mathrm{AV@R}_\lambda(X)\,d\mu(\lambda)$ for every $X$. The endpoint $\lambda=0$ is needed: the worst-case risk measure $\rho(X)=-\operatorname{ess\,inf}X$ is comonotonic and corresponds to $\mu=\delta_0$.

On an atomless probability space the Fatou property is automatic for law-invariant convex risk measures on $L^\infty$, by a theorem of Jouini, Schachermayer and Touzi, so it can be dropped from the hypotheses.

## Depends on

- [Average Value at Risk](average-value-at-risk.md)
- [Distribution-Based Risk Measures](distribution-based-risk-measures.md)
- [Monetary and Convex Risk Measures](../monetary-risk-measures/monetary-and-convex-risk-measures.md)

## Proof depends on

- [Föllmer–Schied Convex Risk Measure Dual Representation](../monetary-risk-measures/follmer-schied-convex-risk-measure-duality.md)
- [Average Value at Risk](average-value-at-risk.md)

## Proof route

By the dual representation on $L^\infty(P)$, a coherent risk measure with the Fatou property is $\rho(X)=\sup_{Q\in\mathcal{Q}}E_Q[-X]$ for a set $\mathcal{Q}$ of probability measures absolutely continuous with respect to $P$; law invariance lets $\mathcal{Q}$ be taken invariant under rearrangements of the density $dQ/dP$. On an atomless space the Hardy–Littlewood inequality shows that the supremum of $E_Q[-X]$ over all $Q$ whose density has a given distribution equals $-\int_0^1 q_\varphi(1-t)\,q_X(t)\,dt=\int_0^1 q_\varphi(t)\,q_{-X}(t)\,dt$, where $q_\varphi$ is the quantile function of the density. Writing the decreasing function $t\mapsto q_\varphi(1-t)$ as a mixture of the functions $\lambda^{-1}\mathbf{1}_{(0,\lambda]}$ identifies this integral with $\int\mathrm{AV@R}_\lambda(X)\,\mu(d\lambda)$ for a probability measure $\mu$ on $(0,1]$. The converse holds because each $\mathrm{AV@R}_\lambda$ is a law-invariant coherent risk measure with the Fatou property and these properties are preserved under mixtures and suprema. In the comonotonic case the risk measure is additive on comonotone pairs, which forces a single maximizing density profile and hence a single $\mu$; mass at $\lambda=0$ accounts for the limiting profile $\mathrm{AV@R}_0$.

## Sources

- Shigeo Kusuoka, "On law invariant coherent risk measures", in *Advances in Mathematical Economics*, Vol. 3, Springer, 2001, pp. 83–95, [doi:10.1007/978-4-431-67891-5_4](https://doi.org/10.1007/978-4-431-67891-5_4).
- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed., de Gruyter, 2016, [doi:10.1515/9783110463453](https://doi.org/10.1515/9783110463453). Theorems 4.62 and 4.93.
