# Two nondecreasing energies for interval wave equations

For $L,c,a>0$ and a real solution $u$ on $0\le x\le L$, write

$$H(t)=\frac12\int_0^L\big(u_t(x,t)^2+c^2u_x(x,t)^2\big)\,dx.$$

Assume $u$ is twice continuously differentiable up to the endpoints on the open time interval under consideration. The following two choices give nondecreasing energies for different reasons.

- If $u_{tt}-c^2u_{xx}-a u_t=0$, $u_x(0,t)+b u_t(0,t)=0$ with $b>0$, and $u(L,t)=0$, then $H'(t)=a\int_0^L u_t^2\,dx+bc^2u_t(0,t)^2\ge0$.
- If $u_{tt}-c^2u_{xx}+a u_t=0$, $u(0,t)=0$ and $u_x(L,t)=0$, then $H'(t)=-a\int_0^L u_t^2\,dx$, but $\frac{d}{dt}\big(e^{2at}H(t)\big)=ac^2e^{2at}\int_0^L u_x^2\,dx\ge0$.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the endpoint derivatives are the continuous traces of the classical derivatives; a fixed zero displacement therefore has zero time derivative there.

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): put $e=(u_t^2+c^2u_x^2)/2$ and $q=-c^2u_tu_x$. Expanding by the product rule and cancelling the mixed-derivative terms yields $e_t+q_x=u_t(u_{tt}-c^2u_{xx})$. The right-hand side is $a u_t^2$ in the first equation and $-a u_t^2$ in the second.
- [Oriented integral balance law](has-deriv-at-integral-of-local-conservat.md): integrating the local law gives $H^\prime=q(0,t)-q(L,t)+\int_0^L(e_t+q_x)\,dx$. In the first case the left flux is $bc^2 u_t(0,t)^2$ and the right flux vanishes because $u_t(L,t)=0$. In the second both fluxes vanish. The product rule then gives $(e^{2at}H)^\prime=e^{2at}(2aH-a\int_0^Lu_t^2\,dx)$, which leaves just the spatial derivative term.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md): the derivative signs give the claimed monotonicity; no strict increase is asserted.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=102), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Determining the two energy signs is posed as an exercise in the Problems to §2.7, Problems 7 and 8, printed pp. 92–93. The displayed identities carry out the suggested differentiation and integration by parts.
