# Heat data at the left end of a half-line

On $x>0$, with diffusivity $k>0$, the heat equation with source $f$ is $u_t-ku_{xx}=f$. The initial temperature is $g(x)=u(x,0)$. The two endpoint data considered separately are the temperature $p(t)=u(0,t)$ (Dirichlet) and the increasing-coordinate derivative $q(t)=u_x(0,t)$ (Neumann), taken from the right. Thus $q$ is not the outward derivative $-u_x(0,t)$.

A classical solution here has continuous derivatives $u_t,u_x,u_{xx}$ in the positive space-time interior. For each $x>0$, $u(x,t)\to g(x)$ as $t\downarrow0$. The endpoint traces are continuous for $t>0$, and the derivative trace belongs to $L^1(0,T)$ for every finite $T>0$. The growth condition used in Remark 3.2.1(d) is: for each $\varepsilon>0$ there is a finite $C_\varepsilon$ such that $|u(x,t)|\le C_\varepsilon e^{\varepsilon x^2}$ for all $x\ge0$ and $t>0$, with $|g(x)|$ satisfying the same kind of bound. In particular the constant in the stated condition does not depend on time.

## Depends on

- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Right derivative of the pressure](../../../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/pressure-right-deriv.md): use the right derivative of the spatial slice at zero when prescribing the Neumann datum.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=116), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§3.2.1–3.2.3, (3.2.1)–(3.2.3), pp. 106–107, (3.2.11)–(3.2.12), p. 108, Remark 3.2.1(d), p. 109, and (3.2.16), p. 110. The trace regularity is the classical setting used here. Remark 3.2.1(d) states the growth bound on the solution and initial datum.
