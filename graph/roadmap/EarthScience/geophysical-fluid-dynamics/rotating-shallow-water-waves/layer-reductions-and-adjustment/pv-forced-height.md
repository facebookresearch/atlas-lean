# The height equation forced by initial potential vorticity

Let $g,H>0$ be constant gravity and rest depth, $c=\sqrt{gH}$ and $f\ne 0$ a constant
Coriolis parameter. On an open region in the horizontal $(x,y)$ plane and an open
time interval containing zero, let $(u,v,\eta)$ be a $C^2$ solution of the flat-bed
[$f$-plane equations linearized about rest](../f-plane-and-beta-plane-shallow-water-equations.md).
Here $(u,v)$ is horizontal velocity and $\eta$ is surface displacement. Write
$\Delta=\partial_x^2+\partial_y^2$, $\zeta=v_x-u_y$ and let $Q_0$ be the initial
[linear potential vorticity anomaly](../../shallow-water-potential-vorticity/linear-pv-anomaly.md):

$$
Q_0(x,y)=\zeta(x,y,0)-\frac{f}{H}\eta(x,y,0).
$$

The displacement satisfies both forms of the height equation:

$$
\eta_{tt}=c^2\Delta\eta-Hf\zeta,\qquad
\eta_{tt}+(f^2-c^2\Delta)\eta=-HfQ_0.
$$

Any steady $C^2$ solution $(u_*,v_*,\eta_*)$ of the same linear system with anomaly
$Q_0$ satisfies

$$
(f^2-c^2\Delta)\eta_*=-HfQ_0,\qquad
(u_*,v_*)=\frac{g}{f}(-\partial_y\eta_*,\partial_x\eta_*).
$$

This is a condition on a steady state, not a claim of convergence to one. For the
one-dimensional problem with discontinuous height data and zero initial velocity,
see [Rossby adjustment of a resting step](../rossby-geostrophic-adjustment-energy-partition.md).

## Depends on

- [Rotating shallow-water equations](../f-plane-and-beta-plane-shallow-water-equations.md)
- [Shallow-water wave speed](../../linear-shallow-water-waves/shallow-water-wave-speed.md)
- [Conservation of the linear shallow-water PV anomaly](../../shallow-water-potential-vorticity/linear-pv-anomaly.md)
- [Pressure as a geostrophic streamfunction](../../geostrophic-balance/pressure-streamfunction.md)

## Proof depends on

- [Symmetry of mixed partial derivatives](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Rotating shallow-water equations](../f-plane-and-beta-plane-shallow-water-equations.md)
- [Shallow-water wave speed](../../linear-shallow-water-waves/shallow-water-wave-speed.md)
- [Conservation of the linear shallow-water PV anomaly](../../shallow-water-potential-vorticity/linear-pv-anomaly.md)
- [Pressure as a geostrophic streamfunction](../../geostrophic-balance/pressure-streamfunction.md)

## Sources

- P. Haynes, [*Large-scale Atmosphere-Ocean Dynamics*](https://www.damtp.cam.ac.uk/user/phh1/atmosocean/atmos-ocean.pdf), University of Cambridge, 10 January 2004, §3.1, (3.5)–(3.7), p. 9; §3.2, (3.10)–(3.15), pp. 10–11, with (3.15) also in its time-independent case; §3.6, (3.31) and (3.36), p. 19, for geostrophic velocity and inversion over a flat bed.
