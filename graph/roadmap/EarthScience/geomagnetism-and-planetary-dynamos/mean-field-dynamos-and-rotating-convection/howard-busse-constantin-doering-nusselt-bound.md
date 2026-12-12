# Howard–Busse and Doering–Constantin Nusselt-number upper bound

In Rayleigh–Bénard convection between no-slip plates, the time-averaged heat transport is bounded by a constant times the square root of the Rayleigh number, uniformly in the Prandtl number.

## Statement

Nondimensionalize Boussinesq convection with the layer depth, the thermal diffusion time and the temperature drop. The fields are $\mathbf{u}=(u,v,w)$ and $T$ on $\mathcal{D}=[0,L_x]\times[0,L_y]\times[0,1]$, periodic in $x$ and $y$. They satisfy:

$$
\mathrm{Pr}^{-1}(\partial_t\mathbf{u}+\mathbf{u}\cdot\nabla\mathbf{u})+\nabla{p}=\nabla^2\mathbf{u}+\mathrm{Ra}\,T\hat{\mathbf{z}},\qquad\nabla\cdot\mathbf{u}=0,\qquad\partial_tT+\mathbf{u}\cdot\nabla{T}=\nabla^2T,
$$

with the boundary conditions:

$$
\mathbf{u}=\mathbf{0}\ \text{at }z=0,1,\qquad{T}=1\ \text{at }z=0,\qquad{T}=0\ \text{at }z=1.
$$

Let the brackets $\langle\cdot\rangle$ denote the volume average over $\mathcal{D}$, and define the Nusselt number as:

$$
\mathrm{Nu}=1+\limsup_{\tau\to\infty}\frac{1}{\tau}\int_0^\tau\langle{w}T\rangle\,dt.
$$

There is an absolute constant $c$, independent of $\mathrm{Pr}$, $L_x$, $L_y$ and the initial data, with the following property. For every $\mathrm{Ra}\ge1$ and every Leray–Hopf weak solution satisfying the energy inequalities, in particular every smooth solution:

$$
\mathrm{Nu}\le{c}\,\mathrm{Ra}^{1/2}.
$$

## Remarks

Howard obtained the bound by maximizing heat flux subject to the power-integral constraints of a statistically stationary flow, and Busse refined the optimal solutions with multi-boundary-layer fields. Doering and Constantin proved the bound for all solutions with the background-field method. They split $T$ into a background profile with boundary layers of thickness of order $\mathrm{Ra}^{-1/2}$ plus a fluctuation, and controlled the fluctuation through a spectral constraint.

## Depends on

- [Boussinesq nondimensionalization and the Rayleigh number](../../solid-earth-geophysics/rayleigh-number-of-a-convecting-layer/boussinesq-nondimensionalization-and-the-rayleigh-number.md)

## Proof depends on

None.

## Sources

- Howard, L. N. (1963). Heat transport by turbulent convection. *Journal of Fluid Mechanics* 17.
- Busse, F. H. (1969). On Howard's upper bound for heat transport by turbulent convection. *Journal of Fluid Mechanics* 37.
- Doering, C. R. and Constantin, P. (1996). Variational bounds on energy dissipation in incompressible flows. III. Convection. *Physical Review E* 53.
