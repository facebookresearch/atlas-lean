# Pressure as a geostrophic streamfunction

Fix a horizontal plane with $x$ eastward and $y$ northward. Let the density $\rho>0$
and Coriolis parameter $f\ne 0$ be constant. Suppose the horizontal velocity $(u,v)$
is in geostrophic balance with a $C^2$ pressure field $p$ on an open part of this plane:

$$
-fv=-\frac{p_x}{\rho},\qquad fu=-\frac{p_y}{\rho}.
$$

Then the scaled pressure is a streamfunction for the velocity, and the horizontal flow
has zero divergence:

$$
\psi=\frac{p}{\rho f},\qquad (u,v)=(-\psi_y,\psi_x),\qquad u_x+v_y=0.
$$

In a homogeneous hydrostatic layer with free surface $z=\eta(x,y)$, constant surface
pressure $p_a$ and constant gravity $g>0$, take $p=p_a+\rho g(\eta-z)$ at fixed height
$z$ inside the fluid. A streamfunction for the same velocity is then
$\psi_s=g\eta/f$; the two streamfunctions differ only by a horizontal constant.

## Depends on

- [Off the equator, geostrophic balance determines the velocity](geostrophic-velocity.md)
- [Hydrostatic pressure in depth coordinates](../../../Physics/fluid-mechanics/hydrostatic-pressure-in-a-fluid-column/hydrostatic-pressure-depth.md)

## Proof depends on

- [Off the equator, geostrophic balance determines the velocity](geostrophic-velocity.md)
- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

- P. Haynes, [*Large-scale Atmosphere-Ocean Dynamics*](https://www.damtp.cam.ac.uk/user/phh1/atmosocean/atmos-ocean.pdf), University of Cambridge, 10 January 2004, §4.8, (4.27) and the text before (4.35), pp. 27–28, for the geostrophic component and pressure streamfunction; §3.1, (3.1), §3.2, (3.10)–(3.12), and §3.6, (3.31), for the free-surface form.
