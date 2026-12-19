# Exponential initial data for absorbing heat flow with constant drift

Fix $k>0$, $c\in\mathbb R$ and $\varepsilon>0$. On the half-line consider $u_t+c u_x=k u_{xx}$ with $u(0,t)=0$ for $t>0$ and initial trace $u(x,0)=e^{-\varepsilon x}$ for $x>0$. Write $\Phi(z)=(2\pi)^{-1/2}\int_{-\infty}^z e^{-v^2/2}\,dv$, $s=\sqrt{2kt}$ and $d_\varepsilon=c+2k\varepsilon$. A bounded classical solution for $x,t>0$ is

$$
 u_\varepsilon(x,t)=e^{(c\varepsilon+k\varepsilon^2)t}\left[e^{-\varepsilon x}\Phi\!\left(\frac{x-d_\varepsilon t}{s}\right)-e^{(c/k+\varepsilon)x}\Phi\!\left(\frac{-x-d_\varepsilon t}{s}\right)\right].
$$

At fixed $x,t>0$ its limit as $\varepsilon\downarrow0$ is the solution for constant initial temperature one and the same zero wall value:

$$
 u_0(x,t)=\Phi\!\left(\frac{x-ct}{s}\right)-e^{cx/k}\Phi\!\left(\frac{-x-ct}{s}\right).
$$

The initial trace is asserted for $x>0$ only: the initial and boundary values disagree at the corner.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../fick-diffusion/gauss.md): write $G_t(z)=e^{-z^2/(4kt)}/\sqrt{4\pi kt}$ for the unit-mass Gaussian; its standard deviation is $s$.
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): the time derivative in the convection–diffusion equation is at fixed $x$, not along a moving observer.

## Proof depends on

- [Integrability against the time-one Gaussian after an affine change](integrable-heat-kernel-mul-affine.md): put $a=c/(2k)$ and $u=e^{ax-ka^2t}v$. Substitution reduces the equation to $v_t=kv_{xx}$ with zero wall value. Oddly extend $e^{-(a+\varepsilon)y}$ from $y>0$ and convolve it with $G_t$. The extension can jump at zero and may grow exponentially at infinity, but the Gaussian and its derivatives dominate this growth at every positive time. Thus differentiating the convolution gives the classical equation in the interior. Oddness gives the zero wall trace. Written back on the half-line the integral is $e^{ax-ka^2t}\int_0^\infty [G_t(x-y)-G_t(x+y)]e^{-(a+\varepsilon)y}\,dy$. Its integrand is nonnegative, and dropping the image term bounds it above by $\int_0^\infty G_t(x-y-ct)e^{-\varepsilon y}\,dy\le1$.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): for a real number $z$ and $d=a+\varepsilon$, completing the square gives $\int_0^\infty G_t(z-y)e^{-dy}\,dy=e^{-dz+kd^2t}\Phi((z-2kdt)/s)$. Evaluate this at $z=x$ and $z=-x$ and subtract to obtain the formula with the displayed sign of $c$. At fixed $x>0$ the first Gaussian tail tends to one and the second to zero as $t\downarrow0$, giving the initial trace. Continuity of the expression in $\varepsilon$ gives the stated positive-time limit; the same calculation with $\varepsilon=0$ verifies the limiting equation and traces.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=133), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 3, Problem 7(c), printed p. 123. Solving the Dirichlet problem for exponential data and finding its zero-exponent limit are posed as an exercise in Problem 7(c). Problem 6(d)–(e), pp. 122–123, gives the exponential substitution, Problem 2(a), p. 121, specifies Dirichlet continuation, and the Gaussian evolution formula is §3.2.4, pp. 111–112.
