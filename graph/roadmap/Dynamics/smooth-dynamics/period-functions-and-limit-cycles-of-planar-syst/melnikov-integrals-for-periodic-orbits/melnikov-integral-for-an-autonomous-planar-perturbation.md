# Melnikov integral for an autonomous planar perturbation

Consider a continuously differentiable planar family $\dot x=f(x)+\varepsilon g(x,\varepsilon)$ on an open phase domain, with real parameter $\varepsilon$ near zero. Suppose $\dot x=f(x)$ has a period annulus. For $a$ in this annulus let $x(s)$ be the unperturbed orbit starting from $a$, let $T(a)$ be its period, and let $\beta_a(s)$ be its transverse variational coefficient. The Melnikov integral at $a$ is

$$
M(a)=\int_0^{T(a)}\frac{\det\!\bigl(f(x(s)),g(x(s),0)\bigr)}{\beta_a(s)\,\|f(x(s))\|^2}\,ds,
$$

where $\det(u,v)=u_1v_2-u_2v_1$ and the norm is Euclidean.

## Depends on

- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Period annulus of a planar system](period-annulus-of-a-planar-system.md)
- [Transverse coefficient of the planar variational equation](transverse-coefficient-of-the-variational-equation.md)
- [Planar determinant for Hippocrates' lunes](../../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=337), AMS Graduate Studies in Mathematics 140, author's preliminary version, §12.4, p. 324, (12.43)–(12.45), and p. 326, (12.55)–(12.57); §6.2, p. 188, regularity convention after (6.7), and §2.5, p. 48, (2.55)–(2.58) for a continuously differentiable parameter family.
