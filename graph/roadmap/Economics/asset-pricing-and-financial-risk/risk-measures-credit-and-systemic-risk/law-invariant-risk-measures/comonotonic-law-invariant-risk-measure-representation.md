# Comonotonic law-invariant risk measures as mixtures of average value at risk

Let $(\Omega,\mathcal{F},P)$ be an atomless probability space, and use coherence, law invariance and $\mathrm{AVaR}_\lambda$ for $\lambda\in[0,1]$ as defined for [Kusuoka's representation](kusuoka-representation-theorem.md), and the Fatou property as defined for the [robust representation](../monetary-risk-measures/follmer-schied-fatou-representation.md). Two random variables $X,Y\in L^\infty(\Omega,\mathcal{F},P)$ are comonotone if

$$
\bigl(X(\omega)-X(\omega')\bigr)\bigl(Y(\omega)-Y(\omega')\bigr)\ge 0\qquad\text{for }P\otimes P\text{-almost all }(\omega,\omega')\in\Omega\times\Omega;
$$

this does not depend on the choice of representatives. A risk measure $\rho$ on $L^\infty(\Omega,\mathcal{F},P)$ is comonotonic if $\rho(X+Y)=\rho(X)+\rho(Y)$ whenever $X$ and $Y$ are comonotone.

**Theorem (Föllmer and Schied).** A law-invariant coherent risk measure $\rho$ on $L^\infty(\Omega,\mathcal{F},P)$ with the Fatou property is comonotonic if and only if there is a probability measure $\mu$ on $[0,1]$ such that

$$
\rho(X)=\int_{[0,1]}\mathrm{AVaR}_\lambda(X)\,\mu(d\lambda),\qquad X\in L^\infty(\Omega,\mathcal{F},P).
$$

The endpoint $\lambda=0$ is needed: the worst-case risk measure $\rho(X)=-\operatorname{ess\,inf}X$ is comonotonic and corresponds to $\mu=\delta_0$.

## Depends on

- [Kusuoka representation of law-invariant coherent risk measures](kusuoka-representation-theorem.md)
- [Robust representation of convex risk measures under the Fatou property](../monetary-risk-measures/follmer-schied-fatou-representation.md)

## Proof depends on

- [Choquet-integral representation of comonotonic monetary risk measures](../monetary-risk-measures/choquet-representation-of-comonotonic-risk-measures.md)
- [Mixture representation of concave distortion functions](concave-distortion-mixture-representation.md)

## Proof route

If $X$ and $Y$ are comonotone, the upper quantile function of $X+Y$ is the sum of those of $X$ and $Y$ almost everywhere, and $\operatorname{ess\,inf}(X+Y)=\operatorname{ess\,inf}X+\operatorname{ess\,inf}Y$; hence each $\mathrm{AVaR}_\lambda$, $\lambda\in[0,1]$, and every mixture of them is comonotonic. Conversely, a comonotonic monetary risk measure is the Choquet integral of the loss $-X$ with respect to a monotone normalized set function; law invariance on an atomless space makes this set function a distortion $\psi\circ P$ of $P$ with $\psi$ increasing, $\psi(0)=0$ and $\psi(1)=1$, and convexity makes $\psi$ concave. A concave distortion has the form $\psi(s)=\mu(\{0\})\,\mathbf{1}_{(0,1]}(s)+\int_{(0,1]}\min(s/\lambda,1)\,\mu(d\lambda)$ for a probability measure $\mu$ on $[0,1]$, and the Choquet integral with respect to $\min(s/\lambda,1)\circ P$ is $\mathrm{AVaR}_\lambda$, while that with respect to $\mathbf{1}_{(0,1]}\circ P$ is $\mathrm{AVaR}_0$.

## Sources

- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 4th ed., de Gruyter, 2016, [doi:10.1515/9783110463453](https://doi.org/10.1515/9783110463453), Chapter 4 (representation of comonotonic law-invariant risk measures as mixtures of average value at risk).
