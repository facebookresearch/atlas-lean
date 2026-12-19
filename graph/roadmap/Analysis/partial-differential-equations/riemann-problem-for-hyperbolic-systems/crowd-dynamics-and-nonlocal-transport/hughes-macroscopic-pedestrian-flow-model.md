# Hughes macroscopic pedestrian flow model

The Hughes model couples a nonlinear conservation law for the pedestrian density $\rho$ with an eikonal equation for a potential $\phi$ that vanishes on the boundary, the target of the crowd; pedestrians move down the gradient of $\phi$ with a speed that decreases with the density.

Let $d \ge 1$ and let $\Omega \subset \mathbb{R}^d$ be a bounded domain with smooth boundary $\partial\Omega$. Let $\rho_{\max} > 0$ and let $v : [0, \rho_{\max}] \to [0, \infty)$ be a decreasing speed with $v(0) = v_{\max} > 0$ and $v(\rho_{\max}) = 0$. The **Hughes pedestrian flow system** for a density $\rho(x, t) \ge 0$ and a potential $\phi(x, t)$ is

$$
\partial_t \rho - \operatorname{div}_x\bigl(\rho\, v(\rho)^2\, \nabla_x \phi\bigr) = 0, \qquad v(\rho)\, |\nabla_x \phi| = 1, \qquad x \in \Omega,\ t \ge 0,
$$

with the boundary condition $\phi(x, t) = 0$ for $x \in \partial\Omega$, $t \ge 0$, and an initial density $\rho(x, 0) = \rho_I(x) \ge 0$. At each time $t$, $\phi(\cdot, t)$ is the viscosity solution of the eikonal equation with this boundary condition. Di Francesco, Markowich, Pietschmann and Wolfram take $v(\rho) = 1 - \rho$ and $\rho_{\max} = 1$.

## Depends on

- [Viscosity solution of a first-order equation](../../viscosity-solutions-of-hamilton-jacobi-equations/is-viscosity-solution.md)

## Proof depends on

- [Viscosity solution of a first-order equation](../../viscosity-solutions-of-hamilton-jacobi-equations/is-viscosity-solution.md)

## Sources

- [M. Di Francesco, P. A. Markowich, J.-F. Pietschmann, and M.-T. Wolfram, On the Hughes' model for pedestrian flow: the one-dimensional case, *J. Differential Equations* 250 (2011), 1334–1362](https://doi.org/10.1016/j.jde.2010.10.015), Section 1, eqs. (1)–(3), and Section 1.1: the model on a bounded domain $\Omega \subset \mathbb{R}^d$ with smooth boundary, with $v(\rho) = 1 - \rho$ and the viscosity solution $\phi$ of the eikonal equation.
- [D. Amadori and M. Di Francesco, The one-dimensional Hughes model for pedestrian flow: Riemann-type solutions, *Acta Math. Sci.* 32 (2012), 259–280](https://doi.org/10.1016/S0252-9602(12)60016-2), Section 1, eq. (1): the same system with a general speed, decreasing on $[0, \rho_{\max}]$ with $v(0) = v_{\max} > 0$ and $v(\rho_{\max}) = 0$, posed on a bounded domain in $\mathbb{R}^2$.
