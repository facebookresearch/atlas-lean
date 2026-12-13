# Taylor's constraint for magnetostrophic dynamos

In a rapidly rotating spherical dynamo where inertia and viscosity are negligible, the azimuthal Lorentz torque must vanish on every cylinder coaxial with the rotation axis.

Let a Boussinesq, electrically conducting fluid fill the ball $V=\{|\mathbf{x}|<a\}$, with uniform reference density $\rho_0$. The ball rotates with constant angular velocity $\boldsymbol{\Omega}=\Omega\hat{\mathbf{z}}$. Use cylindrical coordinates $(s,\phi,z)$. Let $\mathbf{u}$, $\mathbf{B}$, the reduced pressure $p$ and the buoyancy $\Theta$ be smooth, with $\nabla\cdot\mathbf{u}=0$ in $V$ and $\mathbf{u}\cdot\mathbf{n}=0$ on $|\mathbf{x}|=a$. Let $\mathbf{J}=\mu_0^{-1}\nabla\times\mathbf{B}$, and let gravity be central, $\mathbf{g}=-g(r)\hat{\mathbf{r}}$. Assume the magnetostrophic balance, in which inertial and viscous forces are dropped:

$$
2\rho_0\boldsymbol{\Omega}\times\mathbf{u}=-\nabla{p}+\mathbf{J}\times\mathbf{B}+\rho_0\Theta{g}(r)\hat{\mathbf{r}}\quad\text{in }V.
$$

For $0<s<a$, let $C(s)=\{(s,\phi,z):0\le\phi<2\pi,\ |z|<\sqrt{a^2-s^2}\}$ be the geostrophic cylinder. Then the following holds for every $0<s<a$ and every time:

$$
\int_{C(s)}(\mathbf{J}\times\mathbf{B})_\phi\,dS=0.
$$

## Depends on

- [Alfvén's frozen-in magnetic flux theorem](../kinematic-dynamo-and-antidynamo-theorems/alfven-frozen-in-magnetic-flux.md)
- [The vorticity equation of an ideal incompressible fluid](../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

None.

## Sources

- Taylor, J. B. (1963). The magneto-hydrodynamics of a rotating fluid and the earth's dynamo problem. *Proceedings of the Royal Society of London A* 274, pp. 274-283, [DOI:10.1098/rspa.1963.0130](https://doi.org/10.1098/rspa.1963.0130).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*. Cambridge University Press, [DOI:10.1017/9781107588691](https://doi.org/10.1017/9781107588691).
