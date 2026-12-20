# When a finite boundary temperature pulse peaks inside a half-line

Let $k,T>0$. On $x>0$ consider the heat equation $u_t=k u_{xx}$ with zero initial temperature and endpoint temperature one for $0<t<T$ and zero for $t>T$. For fixed $x>0$ put $E_x(t)=\operatorname{erfc}(x/(2\sqrt{kt}))$ when $t>0$, and set $E_x(t)=0$ when $t\le0$. The bounded response given by the Dirichlet heat kernel is $u(x,t)=E_x(t)-E_x(t-T)$. The values assigned to the boundary data at the switching instants do not affect this formula.

At each depth $x>0$ the temperature increases strictly up to a **unique** peak time $t_*>T$ and then decreases strictly. If $t_0=x^2/(6k)$, the peak is determined by

$$
\frac{t_*(t_*-T)}{T}\log\!\left(\frac{t_*}{t_*-T}\right)=t_0,
\qquad \max\{T,t_0\}<t_*<T+t_0.
$$

The delay depends on depth, whereas the time integral does not: $\int_0^\infty u(x,t)\,dt=T$ for every $x>0$.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): write $H(x,s)=(4\pi ks)^{-1/2}e^{-x^2/(4ks)}$ at elapsed time $s>0$.
- [Complementary error function](../fick-diffusion/erfc.md): the complementary error function is normalized by $\operatorname{erfc}(0)=1$. The causal extension by zero used here is a separate definition for $x>0$.

## Proof depends on

- [First spatial derivative of the heat kernel](heat-kernel-dx.md): odd reflection in the source variable gives $G_D(x,y,s)=H(x-y,s)-H(x+y,s)$. The Dirichlet endpoint kernel is $k\partial_y G_D(x,0,s)=-2k\partial_x H(x,s)=P_x(s)$, where $P_x(s)=x e^{-a/s}/(2\sqrt{\pi k}\,s^{3/2})$ and $a=x^2/(4k)$. Convolving the boundary pulse with this kernel integrates $P_x$ from $\max(0,t-T)$ to $t$.
- [Time derivative of the erfc profile](../fick-diffusion/erfc-profile-tderiv-value.md): for $s>0$, $E_x^\prime(s)=P_x(s)$. The integral is therefore $E_x(t)-E_x(t-T)$, nonnegative and at most one. The step profile solves the heat equation by differentiation; for $x>0$ its derivatives extend by zero at the onset because $e^{-a/s}$ dominates inverse powers of $s$. The shifted profile has the same property at $T$. At $x\downarrow0$ the difference has the required trace away from the switching instants.
- [The complementary error function vanishes at infinity](../fick-diffusion/erfc-tendsto-at-top.md): for fixed $x>0$ the limit of $E_x(s)$ as $s\downarrow0$ is zero. For $R>T$, integrating the difference of the two steps up to $R$ gives exactly $\int_{R-T}^R E_x(s)\,ds$. Since $E_x(s)\to1$ as $s\to\infty$, this tends to $T$.
- [The error-function profile solves the diffusion equation](../fick-diffusion/erfc-profile-pde.md): for the two time-translated heat profiles the rate of change is $P_x(t)$ up to switch-off and $P_x(t)-P_x(t-T)$ thereafter. In the second case the logarithm of $P_x(t)/P_x(t-T)$ has the sign of $t_0-TF(v)$, with $v=(t-T)/T$ and $F(v)=v(v+1)\log(1+1/v)$. This function increases from zero to infinity: $F^\prime(v)=(2v+1)\log(1+1/v)-1>0$, since $\log(1+1/v)>1/(v+1)$. Thus there is precisely one sign change, from positive to negative. Finally $P_x$ itself increases up to $t_0=2a/3$ and decreases afterwards by logarithmic differentiation. Equal values at $t_*-T$ and $t_*$ must straddle $t_0$, giving both strict bounds.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=131), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The unit-duration temperature pulse with zero initial data is posed as an exercise in the Problems to Chapter 3, Problem 3, printed p. 121; see also §3.2.2, (3.2.13)–(3.2.14), pp. 108–109. The arbitrary duration, interior peak criterion and time integral are deductions here.
