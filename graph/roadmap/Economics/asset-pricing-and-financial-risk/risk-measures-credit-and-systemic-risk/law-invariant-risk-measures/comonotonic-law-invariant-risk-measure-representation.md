# Comonotonic law-invariant risk measures as mixtures of average value at risk

Let $(\Omega,\mathcal{F},P)$ be an atomless probability space, and use coherence, law invariance and $\mathrm{AVaR}_\lambda$ for $\lambda\in[0,1]$ as defined for [Kusuoka's representation](kusuoka-representation-theorem.md), the Fatou property as defined for the [robust representation](../monetary-risk-measures/follmer-schied-fatou-representation.md), and comonotonicity on $L^\infty(\Omega,\mathcal{F},P)$ as defined for the [Choquet-integral representation](../monetary-risk-measures/choquet-representation-of-comonotonic-risk-measures.md).

**Theorem (Föllmer and Schied).** A law-invariant coherent risk measure $\rho$ on $L^\infty(\Omega,\mathcal{F},P)$ with the Fatou property is comonotonic if and only if there is a probability measure $\mu$ on $[0,1]$ such that

$$
\rho(X)=\int_{[0,1]}\mathrm{AVaR}_\lambda(X)\,\mu(d\lambda),\qquad X\in L^\infty(\Omega,\mathcal{F},P).
$$

The endpoint $\lambda=0$ is needed: the worst-case risk measure $\rho(X)=-\operatorname{ess\,inf}X$ is comonotonic and corresponds to $\mu=\delta_0$.

## Depends on

- [Kusuoka representation of law-invariant coherent risk measures](kusuoka-representation-theorem.md)
- [Robust representation of convex risk measures under the Fatou property](../monetary-risk-measures/follmer-schied-fatou-representation.md)
- [Choquet-integral representation of comonotonic monetary risk measures](../monetary-risk-measures/choquet-representation-of-comonotonic-risk-measures.md)

## Proof depends on

- [Choquet-integral representation of comonotonic monetary risk measures](../monetary-risk-measures/choquet-representation-of-comonotonic-risk-measures.md)
- [Mixture representation of concave distortion functions](concave-distortion-mixture-representation.md)

## Proof route

If $X$ and $Y$ are comonotone, the upper quantile function of $X+Y$ is the sum of those of $X$ and $Y$ almost everywhere, and $\operatorname{ess\,inf}(X+Y)=\operatorname{ess\,inf}X+\operatorname{ess\,inf}Y$; hence each $\mathrm{AVaR}_\lambda$, $\lambda\in[0,1]$, and every mixture of them is comonotonic. Conversely, by the [Choquet-integral representation](../monetary-risk-measures/choquet-representation-of-comonotonic-risk-measures.md), a comonotonic monetary risk measure on $L^\infty(\Omega,\mathcal{F},P)$ is the Choquet integral of the loss $-X$ with respect to a monotone normalized capacity $c$ invariant on $P$-null sets; law invariance on an atomless space makes $c=\psi\circ P$ for a distortion $\psi\colon[0,1]\to[0,1]$ with $\psi$ increasing, $\psi(0)=0$ and $\psi(1)=1$, and convexity makes $\psi$ concave. By the [mixture representation of concave distortion functions](concave-distortion-mixture-representation.md), $\psi(s)=\mu(\{0\})\,\mathbf{1}_{(0,1]}(s)+\int_{(0,1]}\min(s/\lambda,1)\,\mu(d\lambda)$ for a probability measure $\mu$ on $[0,1]$, and the Choquet integral with respect to $\min(s/\lambda,1)\circ P$ is $\mathrm{AVaR}_\lambda$, while that with respect to $\mathbf{1}_{(0,1]}\circ P$ is $\mathrm{AVaR}_0$.

## Sources

- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 3rd revised and extended ed., de Gruyter, 2011, Section 4.7 (Comonotonic risk measures, pp. 228–235).
