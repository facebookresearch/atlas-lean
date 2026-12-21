# Energy change in a half-return

Assume the inner and outer sign conditions and oddness. For $h>0$ start the trajectory at $(0,h)$. Let $(0,P(h))$ be its first intersection with the negative vertical half-axis and write $T(h)>0$ for the elapsed time. Its energy change on this excursion is

$$\Delta(h)=\tfrac12\big(P(h)^2-h^2\big)=-\int_0^{T(h)} x(t)f(x(t))\,dt.$$

The excursion belongs to a periodic orbit precisely when $P(h)=-h$, or equivalently $\Delta(h)=0$. The sign in $P(h)=-h$ matters: $P(h)$ is a signed height, not a radius.

## Depends on

- [Local flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md)
- [Inner and outer sign conditions](inner-and-outer-sign-conditions.md)
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Finite axis hits of a right-half-plane excursion](finite-axis-hits-of-a-right-half-plane-excursion.md)
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the derivative of $(x^2+y^2)/2$ up to the first opposite-axis hit.
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md): uniqueness prevents distinct orbits from crossing in the comparison on p. 218; the general estimate for coincident data in either time direction is §2.4, (2.43), p. 44. It is not by itself the ordering or reflection argument.

## Expansion

Attach the ordering of half-returns for disjoint solution curves and the odd reflection used to identify closure with $P(h)=-h$, together with the energy derivative in (7.27), pp. 216–219.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=229), author’s preliminary version for AMS Graduate Studies in Mathematics 140, §7.2, pp. 216–219, (7.26)–(7.28); first-axis-hit definition between pp. 217–218, and odd reflection of the return on p. 219.
