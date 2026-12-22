# Kusuoka representation of law-invariant coherent risk measures

Let $(\Omega,\mathcal{F},P)$ be an atomless probability space: every $A\in\mathcal{F}$ with $P(A)>0$ contains some $B\in\mathcal{F}$ with $0\lt P(B)\lt P(A)$. A convex risk measure $\rho$ on $L^\infty(\Omega,\mathcal{F},P)$ is coherent if it is also positively homogeneous, $\rho(\lambda X)=\lambda\rho(X)$ for $\lambda\ge 0$, and it is law-invariant if $\rho(X)=\rho(Y)$ whenever $X$ and $Y$ have the same distribution under $P$. For $\lambda\in(0,1]$ the average value at risk at level $\lambda$ is

$$
\mathrm{AVaR}_\lambda(X)=\frac{1}{\lambda}\int_0^\lambda \mathrm{VaR}_\gamma(X)\,d\gamma,\qquad \mathrm{VaR}_\gamma(X)=-q_X^+(\gamma),
$$

where $q_X^+$ is the upper quantile function of $X$. At the endpoint set $\mathrm{AVaR}_0(X):=-\operatorname{ess\,inf}X$, which is the limit of $\mathrm{AVaR}_\lambda(X)$ as $\lambda\downarrow 0$.

**Theorem (Kusuoka, 2001).** A map $\rho\colon L^\infty(\Omega,\mathcal{F},P)\to\mathbb{R}$ is a law-invariant coherent risk measure with the Fatou property if and only if there is a nonempty set $\mathcal{M}$ of probability measures on $(0,1]$ such that

$$
\rho(X)=\sup_{\mu\in\mathcal{M}}\int_{(0,1]}\mathrm{AVaR}_\lambda(X)\,\mu(d\lambda),\qquad X\in L^\infty(\Omega,\mathcal{F},P).
$$

## Depends on

- [Average value at risk](average-value-at-risk.md)
- [Distribution-based risk measures](distribution-based-risk-measures.md)
- [Monetary and convex risk measures](../monetary-risk-measures/monetary-and-convex-risk-measures.md)
- [Robust representation of convex risk measures under the Fatou property](../monetary-risk-measures/follmer-schied-fatou-representation.md)

## Proof depends on

- [Hardy–Littlewood rearrangement inequality](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/hardy-littlewood-rearrangement-inequality.md)
- [Quantile representation on an atomless probability space](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/atomless-quantile-coupling.md)
- [Mixture representation of concave distortion functions](concave-distortion-mixture-representation.md)

## Proof route

By the robust representation under the Fatou property, and because the minimal penalty of a coherent risk measure takes only the values $0$ and $+\infty$, a coherent risk measure with the Fatou property is $\rho(X)=\sup_{Q\in\mathcal{Q}}E_Q[-X]$ for a set $\mathcal{Q}$ of probability measures absolutely continuous with respect to $P$. Law invariance makes the minimal penalty depend on $Q$ only through the distribution of the density $\varphi=dQ/dP$, so $\mathcal{Q}$ may be taken closed under replacing $\varphi$ by any density with the same distribution. By the Hardy–Littlewood inequality, $E_Q[-X]=E[\varphi\,(-X)]\le\int_0^1 q_\varphi(t)\,q_{-X}(t)\,dt$, and on an atomless space the bound is attained by a density with the distribution of $\varphi$, since there $X=q_X(U)$ for some uniformly distributed $U$. With $\psi(t)=q_\varphi(1-t)$, a decreasing nonnegative function with $\int_0^1\psi=1$, the bound equals $\int_0^1\psi(t)\,\mathrm{VaR}_t(X)\,dt$, and writing $\psi(t)=\int_{(0,1]}\lambda^{-1}\mathbf{1}_{(0,\lambda]}(t)\,\mu(d\lambda)$ for a probability measure $\mu$ on $(0,1]$ identifies it with $\int\mathrm{AVaR}_\lambda(X)\,\mu(d\lambda)$. The converse holds because each $\mathrm{AVaR}_\lambda$ with $\lambda\in(0,1]$ is a law-invariant coherent risk measure with the Fatou property, and these properties are preserved under mixtures and suprema.

## Sources

- Shigeo Kusuoka, "On law invariant coherent risk measures", in *Advances in Mathematical Economics*, Vol. 3, Springer, 2001, pp. 83–95, [doi:10.1007/978-4-431-67891-5_4](https://doi.org/10.1007/978-4-431-67891-5_4).
- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed., de Gruyter, 2016, [doi:10.1515/9783110463453](https://doi.org/10.1515/9783110463453), Theorem 4.62, which treats law-invariant convex risk measures that are continuous from above; the coherent case is the one in which the minimal penalty takes only the values $0$ and $+\infty$.
