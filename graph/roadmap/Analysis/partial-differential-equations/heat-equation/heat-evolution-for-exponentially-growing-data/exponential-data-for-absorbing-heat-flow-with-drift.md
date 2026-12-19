# Exponential initial data for absorbing heat flow with constant drift

Fix $k>0$, $c\in\mathbb R$ and $\varepsilon>0$. On the half-line consider $u_t+c u_x=k u_{xx}$ with $u(0,t)=0$ for $t>0$ and initial trace $u(x,0)=e^{-\varepsilon x}$ for $x>0$. Write $\Phi(z)=(2\pi)^{-1/2}\int_{-\infty}^z e^{-v^2/2}\,dv$, $s=\sqrt{2kt}$ and $d_\varepsilon=c+2k\varepsilon$. A bounded classical solution for $x,t>0$ is

$$
 u_\varepsilon(x,t)=e^{(c\varepsilon+k\varepsilon^2)t}\left[e^{-\varepsilon x}\Phi\!\left(\frac{x-d_\varepsilon t}{s}\right)-e^{(c/k+\varepsilon)x}\Phi\!\left(\frac{-x-d_\varepsilon t}{s}\right)\right].
$$

At fixed $x,t>0$ its limit as $\varepsilon\downarrow0$ is a bounded classical solution for constant initial temperature one and the same zero wall value:

$$
 u_0(x,t)=\Phi\!\left(\frac{x-ct}{s}\right)-e^{cx/k}\Phi\!\left(\frac{-x-ct}{s}\right).
$$

The initial trace is asserted for $x>0$ only: the initial and boundary values disagree at the corner.

## Depends on

- [Standard normal CDF](../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)

## Proof depends on

- [Gaussian solution of the diffusion equation on the line](../fick-diffusion/gauss.md)
- [Integrability against the time-one Gaussian after an affine change](integrable-heat-kernel-mul-affine.md)
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Expansion

A good expansion links:

- [The heat kernel has total mass one](../integral-heat-kernel.md), for the unit mass of the Gaussian kernel $e^{-z^2/(4kt)}/\sqrt{4\pi kt}$.
- [The heat kernel is positive](../heat-kernel-pos.md), for the positivity of that kernel.
- A page stating that $\Phi$ is smooth with derivative the standard normal density, and that $\Phi$ tends to $0$ at $-\infty$ and to $1$ at $+\infty$.
- A page for the exact solutions $e^{\alpha x+\beta t}\,\Phi\big((\sigma x-\gamma t)/s\big)$, $\sigma=\pm1$, of $u_t+cu_x=ku_{xx}$ for $t>0$, when $\beta+c\alpha-k\alpha^2=0$ and $\gamma=\sigma(c-2k\alpha)$.
- A page for the half-line integral of the Gaussian kernel against an exponential, $\int_0^\infty G_t(z-y)e^{-dy}\,dy=e^{-dz+kd^2t}\,\Phi\big((z-2kdt)/s\big)$ with $G_t(z)=e^{-z^2/(4kt)}/\sqrt{4\pi kt}$.
- A page for the image representation $u_\varepsilon(x,t)=e^{ax-ka^2t}\int_0^\infty[G_t(x-y)-G_t(x+y)]\,e^{-(a+\varepsilon)y}\,dy$ with $a=c/(2k)$, and the bounds $0<u_\varepsilon<1$ on $x,t>0$.
- A page defining a classical solution of the convection–diffusion equation on the quarter plane $x,t>0$ with a zero wall value and an initial trace on $x>0$, as one-sided limits.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=133), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Chapter 3, for the setting and conventions used here: the Dirichlet problem on the half-line for exponential data, and the question of its zero-exponent limit, are posed as an exercise in Problems to Chapter 3, Problem 7(c), printed p. 123; the exponential substitution is Problem 6(d)–(e), p. 123; Dirichlet continuation is specified in Problem 2(a), p. 121; and the Gaussian evolution formula on the line is Theorem 3.1.3, formulas (3.1.14)–(3.1.15), §3.1.2, p. 103. The main result is derived here.
