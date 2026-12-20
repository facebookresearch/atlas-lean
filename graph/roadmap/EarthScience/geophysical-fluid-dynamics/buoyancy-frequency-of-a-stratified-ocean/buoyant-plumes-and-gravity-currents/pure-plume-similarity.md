# Volume flux of a self-similar pure plume

Consider a steady, axisymmetric turbulent plume rising through still, homogeneous fluid. At height $z>0$ above the ideal point source, the top-hat model takes the upward speed $w$ and buoyancy $b$ to be uniform over a disk of radius $R$. Define the volume, specific momentum and buoyancy fluxes by

$$
Q=\pi R^2w,\qquad M=\pi R^2w^2,\qquad B=Qb.
$$

Only the bulk fluxes have source data: $(Q,M,B)\to(0,0,F_0)$ as $z\downarrow0$, with $F_0>0$. On $z>0$ the buoyancy $b=B/Q$ is a formal variable. Where the Boussinesq approximation applies, it represents gravitational acceleration times the fractional density deficit. The point-source model does not require a positive plume density or a small density contrast all the way to the origin.

Suppose $R$ and $w$ are positive power laws in $z$ (positive coefficients and real exponents). With constant entrainment coefficient $\alpha>0$, the inward entrainment speed is $\alpha w$. If the fluxes are differentiable for $z>0$ and satisfy

$$
\frac{dQ}{dz}=2\pi R\alpha w,\qquad
\frac{dM}{dz}=\pi R^2 b,\qquad \frac{dB}{dz}=0,
$$

then the volume flux at every $z>0$ is

$$
Q(z)=\frac65\left(\frac9{10}\right)^{1/3}\pi^{2/3}\alpha^{4/3}F_0^{1/3}z^{5/3}.
$$

## Depends on

- [Buoyancy acceleration of a displaced Boussinesq parcel](../boussinesq-buoyancy-accel.md)

## Proof depends on

None.

## Sources

- [C. D. McConnochie, C. Cenedese and J. N. McElwaine, *Entrainment into particle-laden turbulent plumes*, arXiv:2109.01240v2 (2021), pp. 2 and 7–8, equations (2)–(4) and (14)][mcconnochie2021entrainment]. The arXiv listing reports acceptance by *Physical Review Fluids* (v2, 14 December 2021; listing read 20 December 2026).
- [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*, Dartmouth ENGS 151, Spring 2026, pp. 3–5 (top-hat balances, similarity powers and source convention)][cushman2026plumes].

[mcconnochie2021entrainment]: https://arxiv.org/abs/2109.01240v2
[cushman2026plumes]: https://cushman.host.dartmouth.edu/courses/engs151/EFM-Plumes-Thermals.pdf
