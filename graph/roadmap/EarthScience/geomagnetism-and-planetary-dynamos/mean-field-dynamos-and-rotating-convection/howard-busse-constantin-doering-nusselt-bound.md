# Howard–Busse and Doering–Constantin Nusselt-number upper bound

Goluskin (2015, arXiv:1506.01656v2, §2.3, pp. 37-38), crediting Doering and Constantin (1996), states that in Rayleigh–Bénard convection between no-slip plates, the time-averaged heat transport is bounded by a constant times the square root of the Rayleigh number, uniformly in the Prandtl number.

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

Goluskin (2015, arXiv:1506.01656v2, §2.3, p. 38), crediting Doering and Constantin (1996), states that there is an absolute constant $c$, independent of $\mathrm{Pr}$, $L_x$, $L_y$ and the initial data, with the following property: for every $\mathrm{Ra}\ge1$ and every Leray–Hopf weak solution satisfying the energy inequalities, in particular every smooth solution,

$$
\mathrm{Nu}\le{c}\,\mathrm{Ra}^{1/2}.
$$

## Depends on

- [Boussinesq nondimensionalization and the Rayleigh number](../../solid-earth-geophysics/rayleigh-number-of-a-convecting-layer/boussinesq-nondimensionalization-and-the-rayleigh-number.md)

## Proof depends on

None.

## Sources

- Doering, C. R. and Constantin, P. (1996). Variational bounds on energy dissipation in incompressible flows. III. Convection. *Physical Review E* 53(6), pp. 5957-5981, [DOI:10.1103/physreve.53.5957](https://doi.org/10.1103/physreve.53.5957), credited for the bound through Goluskin, arXiv:1506.01656v2, §2.3, p. 38 (not read; unverified).
- Goluskin, D. (2015). *Internally heated convection and Rayleigh–Bénard convection*, arXiv:1506.01656v2, Table 2.1 (p. 26), §2.3 (pp. 37-38) and §2.3.2 (p. 42), [arXiv:1506.01656v2](https://arxiv.org/abs/1506.01656v2) (not read; unverified).
