# Columnar motion in a homogeneous hydrostatic layer

Let $g,H,\rho>0$ and the Coriolis parameter $f$ be constant. Use horizontal coordinates
$(x,y)\in\mathbb R^2$ and upward height $z$. An inviscid fluid of density $\rho$ fills
$-H<z<\eta(x,y,t)$, with $H+\eta>0$. Write $V=(u,v)$ for horizontal velocity, $w$ for
vertical velocity, $p$ for pressure and $\nabla_h=(\partial_x,\partial_y)$. Set

$$
D_t=\partial_t+V\cdot\nabla_h+w\partial_z,\qquad J(u,v)=(-v,u).
$$

Suppose the fields are $C^2$ up to the boundaries for $0\le t<T$, with $T>0$, and satisfy

$$
D_t V+fJV=-\frac{1}{\rho}\nabla_h p,\qquad
p_z=-\rho g,\qquad \nabla_h\cdot V+w_z=0.
$$

At the bed let $w=0$. At the surface let $p=p_a$ for constant atmospheric pressure $p_a$
and $w=\eta_t+V\cdot\nabla_h\eta$. Then throughout the layer

$$
p=p_a+\rho g(\eta-z),\qquad -\frac{1}{\rho}\nabla_h p=-g\nabla_h\eta.
$$

Suppose also that $\partial_z V=0$ initially and that every interior point at time $t$
lies on a fluid path back to time zero, with velocity $(V,w)$ along the path. Then
$\partial_z V$ stays zero along all these paths. The horizontal velocity is independent
of height, and $V$ and the thickness $h=H+\eta$ satisfy the nonlinear
[$f$-plane shallow-water equations](../f-plane-and-beta-plane-shallow-water-equations.md).

## Depends on

- [Hydrostatic pressure in depth coordinates](../../../../Physics/fluid-mechanics/hydrostatic-pressure-in-a-fluid-column/hydrostatic-pressure-depth.md)
- [An integral curve on a set of times](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/integral-curves-of-time-dependent-vector-fields/an-integral-curve-on-a-set-of-times.md)
- [Rotating shallow-water equations](../f-plane-and-beta-plane-shallow-water-equations.md)

## Proof depends on

- [Hydrostatic pressure in depth coordinates](../../../../Physics/fluid-mechanics/hydrostatic-pressure-in-a-fluid-column/hydrostatic-pressure-depth.md)
- [Symmetry of mixed partial derivatives](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Zero derivative within a closed interval gives a constant function](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)

## Sources

- G. Flierl, [*Shallow-water or long waves*](https://ocw.mit.edu/courses/12-802-wave-motions-in-the-ocean-and-atmosphere-spring-2004/resources/sw/), MIT OpenCourseWare 12.802, Spring 2004, lecture 9, pp. 3–4: hydrostatic momentum, persistence of zero vertical shear in a homogeneous fluid and the layer equations.
- P. Haynes, [*Large-scale Atmosphere-Ocean Dynamics*](https://www.damtp.cam.ac.uk/user/phh1/atmosocean/atmos-ocean.pdf), University of Cambridge, 10 January 2004, §3.1, (3.1)–(3.4), pp. 8–9: pressure and flat-bed equations given depth-independent horizontal velocity.
