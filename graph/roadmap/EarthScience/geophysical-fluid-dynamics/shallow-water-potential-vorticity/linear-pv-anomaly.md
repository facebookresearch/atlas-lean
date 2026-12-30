# Conservation of the linear shallow-water PV anomaly

Let $g>0$ be gravity, $H>0$ the undisturbed depth and $f\ne 0$ the constant Coriolis
parameter. Let the horizontal velocity $(u,v)$ and surface displacement $\eta$ be a
$C^2$ solution of the [linear rotating shallow-water equations](../rotating-shallow-water-waves/f-plane-and-beta-plane-shallow-water-equations.md)
about rest over a flat bed, on an open horizontal region for an open time interval containing
zero. Write $x,y$ for the horizontal coordinates and $t$ for time. With vertical relative
vorticity $\zeta=v_x-u_y$, use the following normalization of the linear potential
vorticity (PV) anomaly:

$$
Q=\zeta-\frac{f}{H}\eta.
$$

Then $\partial_t Q=0$. At every fixed horizontal position and every time in the interval,

$$
Q(x,y,t)=Q(x,y,0).
$$

For the nonlinear quantity $(\zeta+f)/(H+\eta)$, see [conservation along a fluid trajectory](shallow-water-potential-vorticity-conser.md).
For data at rest with a height jump independent of $y$, see the separate
[step adjustment problem](../rotating-shallow-water-waves/rossby-geostrophic-adjustment-energy-partition.md).

## Depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](../rotating-shallow-water-waves/f-plane-and-beta-plane-shallow-water-equations.md)

## Proof depends on

- [Rotating shallow-water equations on the f-plane and beta-plane](../rotating-shallow-water-waves/f-plane-and-beta-plane-shallow-water-equations.md)
- [Symmetry of mixed partial derivatives](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Zero derivative within a closed interval gives a constant function](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)

## Sources

- P. Haynes, [*Large-scale Atmosphere-Ocean Dynamics*](https://www.damtp.cam.ac.uk/user/phh1/atmosocean/atmos-ocean.pdf), University of Cambridge, 10 January 2004, §3.1, (3.5)–(3.7), p. 9, and §3.2, (3.14) and the following discussion, p. 11, and point (iii), p. 12. Here $Q$ denotes Haynes's $\widetilde P$.
