# Increasing-radius derivative on a circle

Fix $a>0$. Write $(x,y)=(r\cos\theta,r\sin\theta)$ and use $u(r,\theta)$ for the value of a real function in these coordinates. The radial Neumann datum on $r=a$ is the $2\pi$-periodic function $h$ specified by

$$u_r(a,\theta)=h(\theta).$$

The derivative is taken with $\theta$ fixed, in the direction of increasing $r$. Here we use a classical trace convention: on the chosen side, $u_r$ has a continuous extension to the circle with boundary value $h$. The interior problem asks for $u$ harmonic throughout $r<a$ (including the center); the exterior problem asks for $u$ harmonic on $r>a$. In Cartesian coordinates harmonicity means $u_{xx}+u_{yy}=0$. The exterior datum here is still $u_r$, not the outward normal derivative of the exterior domain.

## Depends on

- [The Euclidean plane](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): in the Euclidean plane this is the $C^2$ condition $u_{xx}+u_{yy}=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=240), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.1, p. 219 (polar coordinates); §§6.4.1, 6.5.1, pp. 226–227, 230–232, (6.4.10)–(6.4.11), (6.5.1)–(6.5.2) and exterior radial data preceding (6.5.9). The displayed boundary condition and the direction of differentiation are Ivrii’s; the continuous-extension convention specifies the class of solutions considered here.
