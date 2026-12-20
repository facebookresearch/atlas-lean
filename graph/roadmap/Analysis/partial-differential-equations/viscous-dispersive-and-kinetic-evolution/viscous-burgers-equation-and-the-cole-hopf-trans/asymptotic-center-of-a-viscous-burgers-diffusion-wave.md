# The unique asymptotic center of a viscous Burgers diffusion wave

Let $u_0\in C_c^\infty(\mathbb R;\mathbb R)$ have nonzero integral $M$, let $\nu>0$, and let $u$ be its Cole–Hopf solution of $u_t+uu_x=\nu u_{xx}$. Define

$$
 a=e^{-M/(2\nu)},\quad \theta_0(x)=\exp\!\left(-\frac1{2\nu}\int_{-\infty}^x u_0(y)\,dy\right),\quad S_s(x)=1+(a-1)\mathbf1_{x>s},\quad R_s=\theta_0-S_s.
$$

Put $g(\xi)=(4\pi\nu)^{-1/2}e^{-\xi^2/(4\nu)}$, $\Phi(\xi)=1+(a-1)\int_{-\infty}^\xi g(v)\,dv$ and $U_s(t,x)=-(2\nu/\sqrt t)\Phi^\prime(\xi_s)/\Phi(\xi_s)$, $\xi_s=(x-s)/\sqrt t$. This is the diffusion wave with mass $M$ centered at $s$. The Cole–Hopf solution is $u=-2\nu\,\theta_x/\theta$, where $\theta(t,x)=t^{-1/2}\int_{\mathbb R}g((x-y)/\sqrt t)\,\theta_0(y)\,dy$ for $t>0$. Exactly one constant $s$ satisfies $\|u(t,\cdot)-U_s(t,\cdot)\|_\infty=o(t^{-1})$, namely

$$
 b=-\frac{\int_{\mathbb R}R_0(y)\,dy}{a-1}.
$$

At this center put $J=\int_{\mathbb R}(y-b)R_b(y)\,dy$. There is a constant $C$ depending only on $u_0$ and $\nu$ such that, for all $t\ge1$,

$$
 \sup_{x\in\mathbb R}\left|u(t,x)-U_b(t,x)-\frac{2\nu J}{t^{3/2}}\left(\frac{g^\prime}{\Phi}\right)^{\!\prime}(\xi_b)\right|\le C t^{-2}.
$$

In particular the displayed correction may vanish; there is no assumption that $J\ne0$.

## Depends on

- [Classical existence for the Burgers initial-value problem with bounded data](burgers-solution-solves-initial-value-of.md)
- [Fundamental solution of the heat equation](../../parabolic-equations/heat-equation/heat-kernel.md)

## Proof depends on

- [The heat kernel has total mass one](../../parabolic-equations/heat-equation/integral-heat-kernel.md)
- [The Cole–Hopf field of an exponentially growing positive profile solves Burgers](burgers-from-heat-burgers-of-exp-growth.md)
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [The heat solution at positive times](../../parabolic-equations/heat-equation/heat-kernel-initial-value-construction-in-one-di/heat-solution-of-pos.md)

## Expansion

A good expansion links:

- The splitting $\theta(t,x)=\Phi(\xi_s)+d(t,\xi_s)$ of the Cole–Hopf heat solution into the diffusion-wave profile and the heat evolution of $R_s$, with the resulting exact formula for $u-U_s$ (no page yet).
- The moment expansion of the heat evolution of $R_s$ in powers of $t^{-1/2}$, with coefficients $\int R_s$ and $\int(y-s)R_s$ (no page yet).
- The leading term $-2\nu\,t^{-1}\big(\int R_s\big)(g/\Phi)'(\xi_s)$ of $u-U_s$, which vanishes exactly when $s=b$ (no page yet).
- [The Cole–Hopf field of an exponentially growing positive profile solves Burgers](burgers-from-heat-burgers-of-exp-growth.md)
- [The heat kernel has total mass one](../../parabolic-equations/heat-equation/integral-heat-kernel.md)
- [The heat solution at positive times](../../parabolic-equations/heat-equation/heat-kernel-initial-value-construction-in-one-di/heat-solution-of-pos.md)
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.4, (3.B.7)–(3.B.9), printed pp. 117–118, for the unit-viscosity similarity setting. The main result is derived here.
