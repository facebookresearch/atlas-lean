# The unique asymptotic center of a viscous Burgers diffusion wave

Let $u_0\in C_c^\infty(\mathbb R;\mathbb R)$ have nonzero integral $M$, let $\nu>0$, and let $u$ be its Cole–Hopf solution of $u_t+uu_x=\nu u_{xx}$. Define

$$
 a=e^{-M/(2\nu)},\quad \theta_0(x)=\exp\!\left(-\frac1{2\nu}\int_{-\infty}^x u_0(y)\,dy\right),\quad S_s(x)=1+(a-1)\mathbf1_{x>s},\quad R_s=\theta_0-S_s.
$$

Put $g(\xi)=(4\pi\nu)^{-1/2}e^{-\xi^2/(4\nu)}$, $\Phi(\xi)=1+(a-1)\int_{-\infty}^\xi g(v)\,dv$ and $U_s(t,x)=-(2\nu/\sqrt t)\Phi^\prime(\xi_s)/\Phi(\xi_s)$, $\xi_s=(x-s)/\sqrt t$. This is the diffusion wave with mass $M$ centered at $s$. Exactly one constant $s$ satisfies $\|u(t,\cdot)-U_s(t,\cdot)\|_\infty=o(t^{-1})$, namely

$$
 b=-\frac{\int_{\mathbb R}R_0(y)\,dy}{a-1}.
$$

At this center put $J=\int_{\mathbb R}(y-b)R_b(y)\,dy$. There is a constant $C$ depending only on $u_0$ and $\nu$ such that, for all $t\ge1$,

$$
 \sup_{x\in\mathbb R}\left|u(t,x)-U_b(t,x)-\frac{2\nu J}{t^{3/2}}\left(\frac{g^\prime}{\Phi}\right)^{\!\prime}(\xi_b)\right|\le C t^{-2}.
$$

In particular the displayed correction may vanish; there is no assumption that $J\ne0$.

## Depends on

- [Classical existence for the Burgers initial-value problem with bounded data](burgers-solution-solves-initial-value-of.md): $u=-2\nu\partial_x\log\theta$, where $\theta$ is heat evolution of the positive profile $\theta_0$. Using a finite anchor to the left of the support gives exactly the integral from $-\infty$. The compact smooth datum is in particular bounded and continuous.
- [Fundamental solution of the heat equation](../../heat-equation/heat-kernel.md): the line heat kernel of diffusivity $\nu$ is $G_t(x)=t^{-1/2}g(x/\sqrt{t})$. The coordinate $\xi_s$ is centered before rescaling; the center is a distance in the original spatial coordinate.

## Proof depends on

- [The heat kernel has total mass one](../../heat-equation/integral-heat-kernel.md): convolution with the positive mass-one Gaussian gives $G_t*S_s=\Phi(\xi_s)$ by a change of variable. This profile solves the heat equation at positive time, with values between $\min(1,a)>0$ and $\max(1,a)$. For any smooth positive heat solution $H$, differentiating $(\log H)_t=\nu[(\log H)_{xx}+((\log H)_x)^2]$ gives the Burgers equation for $-2\nu(\log H)_x$. In particular $U_s$ solves it and has integral $-2\nu\log(\Phi(+\infty)/\Phi(-\infty))=-2\nu\log a=M$. The same positivity gives $\theta(t,x)\ge\inf\theta_0>0$, uniformly in $x,t$. Since $\theta_0$ is identically $1$ far to the left and $a$ far to the right, each $R_s$ is bounded and compactly supported.
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md): fix $s$, set $\xi=\xi_s$, $I_s=\int R_s$, $J_s=\int(y-s)R_s(y)dy$. The heat field in the scaled variable is $\Phi(\xi)+d(t,\xi)$ with

$$
 d(t,\xi)=t^{-1/2}\int g(\xi-(y-s)/\sqrt{t})R_s(y)\,dy.
$$

Taylor expansion through first order gives $d=t^{-1/2}I_s g-t^{-1}J_s g^\prime+O(t^{-3/2})$, with the same expansion differentiated once in $\xi$. Indeed for derivative order $k=0,1$ the error is bounded by $\tfrac12t^{-3/2}\|g^{(k+2)}\|_\infty\int |y-s|^2|R_s(y)|dy$. The derivatives are polynomials times a Gaussian and are bounded on the entire real line; this also justifies differentiation under the integral. These two estimates are uniform in $\xi$ and valid for all $t\ge1$.
- [The heat solution at positive times](../../heat-equation/heat-kernel-initial-value-construction-in-one-di/heat-solution-of-pos.md): in the scaled coordinate the exact difference of the two logarithmic derivatives is

$$
 u-U_s=-\frac{2\nu}{\sqrt{t}}\left(\frac{d}{\Phi}\right)^\prime\frac{\Phi}{\Phi+d}.
$$

The quotient on the right is $1+O(t^{-1/2})$ uniformly because $\Phi+d=\theta$ is bounded below. The expansion therefore gives $u-U_s=-2\nu I_s t^{-1}(g/\Phi)^\prime(\xi_s)+O(t^{-3/2})$, uniformly for a fixed $s$ (constant depending on $s,u_0,\nu$). The function $g/\Phi$ is positive and tends to zero at both ends, so its derivative is not identically zero. Since $x\mapsto\xi_s$ covers the whole line for each $t$, the norm of the difference is $o(t^{-1})$ precisely if $I_s=0$. Integrating the difference of the two step functions, with the interval oriented if $s<0$, gives $I_s=I_0+(a-1)s$. The nonzero mass gives $a\ne1$, proving existence and uniqueness of $b$.

At $s=b$, both $d$ and its first derivative are $O(t^{-1})$. Hence the quotient factor is now $1+O(t^{-1})$ and $(d/\Phi)^\prime=-J t^{-1}(g^\prime/\Phi)^\prime+O(t^{-3/2})$. Multiplying proves the uniform $O(t^{-2})$ bound with the sign stated. Its constant uses only $\nu$, the lower bounds for $\Phi$ and $\theta$, bounded derivatives of $g,\Phi$, and the absolute moments through order two of $R_b$ about $b$. These are fixed by $u_0,\nu$; none depends on $x$ or $t$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.4, (3.B.7)–(3.B.9), printed pp. 117–118, for the unit-viscosity similarity setting. The mass-matched translation for general compact data, its uniqueness at order $o(t^{-1})$, the next profile and its uniform remainder are deductions here.
