# Reduced gravity at a shallow interface

Consider an inviscid, nonrotating lower layer of constant density $\rho$ beneath a much
deeper fluid of constant density $\rho_a$, with $0<\rho_a<\rho$. Let $g>0$ be constant
gravity, $x$ horizontal distance, $t$ time and $z$ height above a flat bed. Use the
one-active-layer approximation: the ambient fluid supplies hydrostatic pressure, with
no horizontal pressure gradient at a fixed level $Z$ above the interface. Its motion
and mixing across the interface are neglected.

Let the interface height $h(x,t)$ and lower-layer velocity $u(x,t)$ be $C^1$ on an open
space-time region with $0<h<Z$. Suppose the pressure $p$ is continuous up to and across
the interface and up to $Z$, where $p=p_T(t)$. Assume hydrostatic balance $p_z=-\rho g$
below the interface and $p_z=-\rho_a g$ above it. Suppose the lower layer obeys

$$
h_t+\partial_x(hu)=0,\qquad u_t+u u_x=-\frac{1}{\rho}\partial_x p
\quad (0<z<h),
$$

where the pressure derivative is taken at fixed $z$. Then the interface slope drives
the lower layer with **reduced gravity**:

$$
g'=g\frac{\rho-\rho_a}{\rho},\qquad
-\frac{1}{\rho}\partial_x p=-g' h_x,\qquad u_t+u u_x+g'h_x=0.
$$

The two characteristic speeds of the resulting system for $(h,u)$ are
$u-\sqrt{g'h}$ and $u+\sqrt{g'h}$. These are local propagation speeds in the wet
interior, not a boundary condition for a moving front.

## Depends on

- [Hydrostatic pressure in depth coordinates](../../../../Physics/fluid-mechanics/hydrostatic-pressure-in-a-fluid-column/hydrostatic-pressure-depth.md)
- [Coefficient matrix of the primitive shallow-water equations](../../nonlinear-shallow-water-equations/shallow-water-primitive-matrix.md)

## Proof depends on

- [Hydrostatic pressure in depth coordinates](../../../../Physics/fluid-mechanics/hydrostatic-pressure-in-a-fluid-column/hydrostatic-pressure-depth.md)
- [Zero derivative within a closed interval gives a constant function](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)
- [Primitive equations as a quasilinear system](../../nonlinear-shallow-water-equations/shallow-water-primitive-iff-quasilinear.md)
- [Characteristic speeds of the shallow-water equations](../../nonlinear-shallow-water-equations/shallow-water-characteristic-speeds.md)

## Sources

- A. J. Hogg, M. M. Nasr-Azadani, M. Ungarish and E. Meiburg, [*Sustained gravity currents in a channel*](https://people.maths.bris.ac.uk/~maajh/PDFPapers/JFMSustainedGravityCurrent.pdf), J. Fluid Mech. 798 (2016), §2, (2.1)–(2.5), pp. 856–857, for the hydrostatic pressure and layer balances before neglecting ambient acceleration.
- A. J. Hogg, [*Lock-release gravity currents and dam-break flows*](https://people.maths.bris.ac.uk/~maajh/PDFPapers/JFMLockRelease.pdf), J. Fluid Mech. 569 (2006), §2, (2.1)–(2.2) and the discussion of ambient depth, p. 64, and the scalings and (2.7)–(2.9), p. 65, for the single-layer model and characteristics, written here in dimensional variables.
