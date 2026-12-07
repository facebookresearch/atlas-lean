# The vorticity equation of an ideal incompressible fluid

For an inviscid incompressible fluid of constant density under a conservative body force, the vorticity $\Omega = \nabla\times v$ obeys $\partial_t\Omega + \nabla\times(\Omega\times v) = 0$, in which pressure and body force no longer appear.

Let $U \subseteq \mathbb R^3$ and $J \subseteq \mathbb R$ be open, $\rho > 0$ constant, and let $v \in C^2(U\times J; \mathbb R^3)$, $p \in C^2(U\times J)$ and $\phi \in C^2(U\times J)$ satisfy Euler's equations

$$\frac{\partial v}{\partial t} + (v\cdot\nabla)v = -\frac{\nabla p}{\rho} - \nabla\phi, \qquad \nabla\cdot v = 0 .$$

Then $\Omega = \nabla\times v$ satisfies, on $U\times J$,

$$\frac{\partial\Omega}{\partial t} + \nabla\times(\Omega\times v) = 0, \qquad \text{equivalently} \qquad \frac{\partial\Omega}{\partial t} + (v\cdot\nabla)\Omega = (\Omega\cdot\nabla)v,$$

and $\nabla\cdot\Omega = 0$. If $\Omega = 0$ on all of $U\times J$ and $U$ is simply connected, then $v = \nabla\Phi$ with $\Delta\Phi = 0$: irrotational incompressible flow is potential flow with a harmonic potential.

## Depends on

None.

## Proof depends on

None.

## Expansion

Use $(v\cdot\nabla)v = \Omega\times v + \tfrac12\nabla|v|^2$ to rewrite Euler's equation as $\partial_t v + \Omega\times v = -\nabla(p/\rho + \phi + \tfrac12|v|^2)$, and take the curl; the curl of a $C^2$ gradient vanishes and $\partial_t$ commutes with the curl for $C^2$ fields. The second form uses $\nabla\times(\Omega\times v) = (v\cdot\nabla)\Omega - (\Omega\cdot\nabla)v + \Omega(\nabla\cdot v) - v(\nabla\cdot\Omega)$ with both divergences zero. With viscosity $\eta$ the right side becomes $(\eta/\rho)\nabla^2\Omega$ (source Eq. (41.17)), and the dimensionless form brings in the Reynolds number. Helmholtz's and Kelvin's theorems, that vortex lines move with the fluid and circulation around a material loop is constant, are the integrated forms, obtained by transporting lines and loops along the flow.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 40-2, Eqs. (40.6)–(40.9), and Section 40-5; free online edition, California Institute of Technology, [Chapter 40](https://www.feynmanlectures.caltech.edu/II_40.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 41-2, Eq. (41.17), and Section 41-3, Eq. (41.23); free online edition, California Institute of Technology, [Chapter 41](https://www.feynmanlectures.caltech.edu/II_41.html).
