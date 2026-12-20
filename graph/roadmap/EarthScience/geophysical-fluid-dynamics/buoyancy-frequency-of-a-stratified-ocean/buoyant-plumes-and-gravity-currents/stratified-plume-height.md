# Rise height of a plume in uniform stratification

Consider a steady axisymmetric top-hat plume in a still Boussinesq ambient with constant buoyancy frequency $N>0$. For a density gradient $-\beta<0$ in the upward direction, $N^2=g\beta/\rho_0$ with gravitational acceleration $g>0$ and reference density $\rho_0>0$.

At height $z$ let $R$ be the plume radius, $w$ the upward speed and $b$ the signed buoyancy relative to the local ambient. Write $Q=\pi R^2 w$, $M=Qw$ and $B=Qb$ for the volume, specific momentum and buoyancy fluxes. For constant entrainment coefficient $\alpha>0$ the rising branch with source flux $F_0>0$ and top $H>0$ has $Q,M>0$ on $0<z<H$ and obeys

$$
\frac{dQ}{dz}=2\alpha\sqrt{\pi M},\qquad
\frac{dM}{dz}=\frac{QB}{M},\qquad
\frac{dB}{dz}=-N^2 Q.
$$

The fluxes are differentiable on that open interval. Only their limits are prescribed at the ideal point source: $(Q,M,B)\to(0,0,F_0)$ as $z\downarrow0$. Here $b=B/Q$ is formal; there is no requirement of positive physical densities with small relative contrast down to $z=0$. The top is the end of the ascent, $M/Q\to0$ as $z\uparrow H$, not the level of zero buoyancy.

Put $L=(F_0/N^3)^{1/4}$ and $x=z/L$. For any such branch the rescaled fluxes

$$
q(x)=\frac{Q(Lx)}{NL^3},\qquad m(x)=\frac{M(Lx)}{N^2L^4},\qquad f(x)=\frac{B(Lx)}{F_0}
$$

satisfy the same flux equations and endpoint conditions with $F_0=N=1$ and unchanged $\alpha$. For a fixed dimensionless branch ending at $x_*$, the rise height in physical units is

$$
H=x_*\left(\frac{F_0}{N^3}\right)^{1/4}.
$$

## Depends on

- [Buoyancy frequency of a linear profile and its stability signs](../brunt-vaisala-from-gradient.md)
- [Buoyancy acceleration of a displaced Boussinesq parcel](../boussinesq-buoyancy-accel.md)

## Proof depends on

None.

## Sources

- [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*, Dartmouth ENGS 151, Spring 2026, pp. 3, 5–6 and 11 (balances, source data, length and speed scales, rest level and density gradient)][cushman2026plumes]. The scaling is expressed here in bulk fluxes.
- [K. A. Emanuel, *Atmospheric Convection*, Oxford University Press (1994), §2.7, p. 28, equations (2.7.5)–(2.7.7) (top-hat equations), and §2.8, pp. 35–36 (maximum-height scaling)][emanuel1994convection].

[cushman2026plumes]: https://cushman.host.dartmouth.edu/courses/engs151/EFM-Plumes-Thermals.pdf
[emanuel1994convection]: https://texmex.mit.edu/pub/emanuel/CLASS/12.S990/oxtwo.pdf
