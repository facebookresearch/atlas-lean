# Half-line heat data from endpoint flux samples

Let $k,T>0$ and $g\in L^1(0,\infty;\mathbb R)$. Let $u$ be the reflected Gaussian solution of $u_t=ku_{xx}$ on the positive half-line with initial temperature $g$ and $u(0,t)=0$. That is, with $G_t(z)=(4\pi kt)^{-1/2}e^{-z^2/(4kt)}$, $u(x,t)=\int_0^\infty[G_t(x-y)-G_t(x+y)]g(y)\,dy$ for $t>0$. Write $J_g(t)=k\,u_x(0+,t)$ for the outward heat flux: the sign accounts for the outward normal at the left endpoint. The countable set of exact samples

$$
 J_g\!\left(\frac{T}{n+1}\right),\qquad n=0,1,2,\ldots,
$$

determines $g$ up to equality almost everywhere. No finite first moment of $g$ is required.

This does not give stable inversion in the supremum norm of the samples. In fact there are nonnegative functions $g_R$ of unit $L^1$ norm for which $\sup_{0<t\le T}|J_{g_R}(t)|\to0$ as $R\to\infty$, even if the entire flux trace up to $T$ is observed.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../../partial-differential-equations/heat-equation/fick-diffusion/gauss.md)

## Proof depends on

- [Gauss xderiv value](../../partial-differential-equations/heat-equation/fick-diffusion/gauss-xderiv-value.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=116), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.3)–(3.2.4), printed pp. 106–107, for the Gaussian and its reflected Dirichlet kernel. Deriving the half-line Dirichlet solution formula by continuation is posed as an exercise in Problem 2(a), printed p. 121. The main result is derived here.
