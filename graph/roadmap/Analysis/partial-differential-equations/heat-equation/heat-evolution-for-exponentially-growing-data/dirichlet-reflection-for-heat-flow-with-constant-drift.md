# Dirichlet reflection for heat flow with constant drift

Let $k>0$, $c\in\mathbb R$, $a=c/(2k)$ and $G_t(s)=(4\pi kt)^{-1/2}e^{-s^2/(4kt)}$. For the equation $u_t+c u_x=k u_{xx}$ on $x>0$ with $u(0,t)=0$ and initial value $g$, a Dirichlet solution for $t>0$ is

$$u(x,t)=e^{ax-ka^2t}\int_0^\infty [G_t(x-y)-G_t(x+y)]e^{-ay}g(y)\,dy.$$

Sufficient data for this formula are continuous bounded real $g$ on the closed half-line with $g(0)=0$. On $0<x<L$ with homogeneous Dirichlet values at both ends, take continuous real $g$ with $g(0)=g(L)=0$. Let $H$ be the odd $2L$-periodic extension of $y\mapsto e^{-ay}g(y)$ from $[0,L]$. The corresponding formula is

$$u(x,t)=e^{ax-ka^2t}\int_{\mathbb R}G_t(x-y)H(y)\,dy.$$

In contrast, a homogeneous Neumann condition on $u$ becomes $v_x+av=0$ for the heat variable $v=e^{-ax+ka^2t}u$. Except in the drift-free case, direct even reflection of $v$ implements a different condition.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../fick-diffusion/gauss.md): the Gaussian here has diffusivity $k$ and total mass one.
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): a classical solution is differentiated at fixed position in time and at fixed time in space.

## Proof depends on

- [Product rule for partial derivatives](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md): substitute $u=e^{ax-ka^2t}v$. The coefficient of $v_x$ in $e^{-ax+ka^2t}(u_t+cu_x-ku_{xx})$ is $c-2ka=0$, and the coefficient of $v$ is $ca-2ka^2=0$. This leaves $v_t-kv_{xx}$. Reflection of the original equation reverses the sign of the drift, so ordinary odd or even continuation of $u$ does not generally preserve its equation when $c\ne0$. The boundary derivative is $u_x=e^{ax-ka^2t}(v_x+av)$.
- [Time derivative of the time-scaled heat solution for exponentially growing data](heat-solution-has-deriv-at-time-scaled-o.md): on the line, take the heat convolution of the odd extension of the gauged half-line datum. The extension grows at most as $\|g\|_\infty e^{|a||y|}$; the periodic extension for the interval is bounded. Thus both line convolutions solve the heat equation. Since the Gaussian is even, reflection about zero keeps each convolution odd; the periodic convolution is also odd about $L$. The required endpoint values follow. In the half-line case, splitting the line integral at zero gives exactly the difference of Gaussians.
- [The time-scaled heat solution is smooth for exponentially growing data](heat-solution-cont-diff-on-scaled-of-exp.md): both convolutions are smooth at positive times since their extended data grow at most exponentially.
- [Initial trace of the time-scaled heat solution for exponentially growing data](heat-solution-tendsto-zero-scaled-of-exp.md): the gauged extensions are continuous across the reflecting points because the original data vanish there. Taking $t\downarrow0$ in either convolution recovers $e^{-ax}g(x)$ on the original domain, and multiplication by $e^{ax-ka^2t}$ restores $g(x)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=133), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The continuation question, exponential substitution and Dirichlet formulas are posed as an exercise in Chapter 3, Problem 6(c–e), printed pp. 122–123, with drift equation (7) on p. 122. Compare §3.2.1, (3.2.4)–(3.2.7), p. 107, for reflected heat kernels.
