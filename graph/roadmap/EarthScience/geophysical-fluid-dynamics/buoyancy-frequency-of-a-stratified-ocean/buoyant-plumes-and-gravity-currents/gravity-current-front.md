# Froude closure for a gravity-current front

Consider an inertia-dominated gravity current spreading horizontally into a still ambient fluid. Measure the outward front speed $U$ relative to that ambient. For densities $0<\rho_1<\rho_2$ of the lighter and denser fluids and gravitational acceleration $g>0$, use the positive reduced gravity $g'=g(1-\rho_1/\rho_2)$, with the denser fluid as reference.

The **constant Froude number box model** represents the current by a layer of uniform thickness $h>0$, its volume divided by its footprint area. For a prescribed dimensionless coefficient $\mathrm{Fr}>0$, its front-speed law is

$$
U=\mathrm{Fr}\sqrt{g'h}.
$$

Here $\mathrm{Fr}$ uses the box thickness, not an independently measured local depth at the nose.

## Depends on

- [Buoyancy acceleration of a displaced Boussinesq parcel](../boussinesq-buoyancy-accel.md)

## Proof depends on

None.

## Sources

- [E. H. Fyhn, K. Y. Lervåg, Å. Ervik and Ø. Wilhelmsen, *A consistent reduction of the two-layer shallow-water equations to an accurate one-layer spreading model*, Physics of Fluids 31 (2019), 122103, arXiv:1902.04648v3, §I, pp. 1–2, equations (1) and (3)][fyhn2019spreading].
- [F. A. Blanchette, *Sedimentation in a Stratified Ambient*, MIT doctoral thesis (2003), §3.1, pp. 52–54, equation (3.6) and the box approximation following (3.10)][blanchette2003sedimentation].

[fyhn2019spreading]: https://arxiv.org/abs/1902.04648v3
[blanchette2003sedimentation]: https://faculty.ucmerced.edu/fblanchette/research/main.pdf
