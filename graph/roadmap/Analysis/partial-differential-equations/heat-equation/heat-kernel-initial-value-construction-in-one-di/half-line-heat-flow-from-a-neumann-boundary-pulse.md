# Half-line heat flow driven by a unit boundary derivative and its switch-off

Consider $u_t=ku_{xx}$ on $x>0$, $t>0$, with $k>0$, zero initial temperature and prescribed increasing-coordinate derivative $u_x(0,t)$. Put $S(x,t)=0$ for $t\le0$. For $t>0$ set

$$S(x,t)=x\operatorname{erfc}\!\left(\frac{x}{2\sqrt{kt}}\right)-2\sqrt{\frac{kt}{\pi}}\exp\!\left(-\frac{x^2}{4kt}\right).$$

For a constant unit boundary derivative the solution given by the Neumann heat kernel is $S(x,t)$. For a unit pulse from time zero to time one it is $S(x,t)-S(x,t-1)$. The latter has boundary derivative $1$ for $0<t<1$ and $0$ for $t>1$. The pulse is understood as boundary data almost everywhere in time: the integral does not see the assigned value at the jump. In fact, the spatial right derivative of this solution at $(0,1)$ is $1$, not $0$.

## Depends on

- [Complementary error function](../fick-diffusion/erfc.md): $\operatorname{erfc}(z)=1-(2/\sqrt{\pi})\int_0^z e^{-v^2}\,dv$.
- [Fundamental solution of the heat equation](../heat-kernel.md): for diffusivity $k$ and elapsed time $s$, the one-dimensional Gaussian is $H(x,s)=(4\pi ks)^{-1/2}e^{-x^2/(4ks)}$.

## Proof depends on

- [Derivative of the complementary error function](../fick-diffusion/erfc-deriv.md): for $t>0$, differentiating the displayed formula gives $S_x=\operatorname{erfc}(x/(2\sqrt{kt}))$: the Gaussian terms from the two spatial derivatives cancel. A time differentiation gives $S_t=-\sqrt{k/(\pi t)}e^{-x^2/(4kt)}=kS_{xx}$. Thus $S_x(0,t)=1$. Since $S_t=-2kH(x,t)$ and $S(x,0)=0$, this is exactly the unit-input endpoint integral $-k\int_0^t2H(x,s)\,ds$ from the reflected Neumann kernel. At $x=0$ the kernel singularity is integrable in time.
- [The complementary error function vanishes at infinity](../fick-diffusion/erfc-tendsto-at-top.md): as $t\downarrow0$, both terms tend to zero for fixed $x>0$; at $x=0$ the value is $-2\sqrt{kt/\pi}$. For the pulse the convolution subtracts the delayed unit input, hence the difference of the two profiles. For fixed $x>0$ the delayed Gaussian and all its derivatives vanish as its elapsed time decreases to zero (the exponential dominates each inverse power); the interior heat equation therefore holds even at $t=1$. At the wall the two unit derivatives cancel only for $t>1$. At the switching time itself the delayed profile is identically zero as a function of $x$; its spatial derivative there is zero, leaving the undelayed unit derivative.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=132), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The unit boundary derivative and the switched pulse, both with zero initial data, are posed as an exercise in Chapter 3, Problem 4, printed p. 122. See §3.2, (3.2.5), p. 107, and (3.2.15), p. 109, for reflection and the signed Neumann boundary term.
