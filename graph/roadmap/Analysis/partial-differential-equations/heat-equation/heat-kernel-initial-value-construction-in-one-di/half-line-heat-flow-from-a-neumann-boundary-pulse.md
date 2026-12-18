# Half-line heat flow driven by a unit boundary derivative and its switch-off

Consider $u_t=ku_{xx}$ on $x>0$, $t>0$, with $k>0$, zero initial temperature and prescribed increasing-coordinate derivative $u_x(0,t)$. The solution given by the Neumann heat kernel is $u(x,t)=-k\int_0^t 2H(x,t-\tau)\,u_x(0,\tau)\,d\tau$ for $x\ge0$, $t>0$, where $H$ is the one-dimensional heat kernel. Put $S(x,t)=0$ for $t\le0$. For $t>0$ set

$$S(x,t)=x\operatorname{erfc}\!\left(\frac{x}{2\sqrt{kt}}\right)-2\sqrt{\frac{kt}{\pi}}\exp\!\left(-\frac{x^2}{4kt}\right).$$

For a constant unit boundary derivative the solution given by the Neumann heat kernel is $S(x,t)$. For a unit pulse from time zero to time one it is $S(x,t)-S(x,t-1)$. The latter has boundary derivative $1$ for $0<t<1$ and $0$ for $t>1$. The pulse is understood as boundary data almost everywhere in time: the integral does not see the assigned value at the jump. In fact, the spatial right derivative of this solution at $(0,1)$ is $1$, not $0$.

## Depends on

- [Complementary error function](../fick-diffusion/erfc.md): $\operatorname{erfc}(z)=1-(2/\sqrt{\pi})\int_0^z e^{-v^2}\,dv$.
- [Fundamental solution of the heat equation](../heat-kernel.md): for diffusivity $k$ and elapsed time $s$, the one-dimensional Gaussian is $H(x,s)=(4\pi ks)^{-1/2}e^{-x^2/(4ks)}$.

## Proof depends on

- [Derivative of the complementary error function](../fick-diffusion/erfc-deriv.md)
- [The complementary error function vanishes at infinity](../fick-diffusion/erfc-tendsto-at-top.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=132), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The half-line Neumann problem with zero initial data, the reflected Neumann kernel and the sign of its boundary term follow §3.2, (3.2.5), p. 107, and (3.2.15), p. 109. The unit boundary derivative and the switched pulse as boundary data are those of Chapter 3, Problem 4, printed p. 122, which poses the problem without stating its solution.

The main result is derived here.
