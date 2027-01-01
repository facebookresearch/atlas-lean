# Spherical means far from the support as plane integrals

Let $g:\mathbb R^3\to\mathbb R$ be continuous with $g(y)=0$ for $|y|>A$, where $A>0$. Let $\omega\in\mathbb R^3$ be a unit vector, $R>A$ and $t>0$, and let $dv$ be Lebesgue measure on the plane $\omega^\perp$. Then the [spherical mean](spherical-mean.md) of $g$ about $R\omega$ satisfies

$$
4\pi t\,M_tg(R\omega)=\int_{v\in\omega^\perp,\ |v|<t}g\Bigl(v+\bigl(R-\sqrt{t^2-|v|^2}\bigr)\omega\Bigr)\frac{dv}{\sqrt{t^2-|v|^2}} .
$$

If also $t>A$, then the integrand is $0$ for $|v|>A$, so the integral is one of a bounded function over the disc $|v|\le A$.

For $t=R+s$ with $s$ fixed and $R\to\infty$ the surface of integration approaches the plane $\{y:y\cdot\omega=-s\}$, since $R-\sqrt{t^2-|v|^2}=-s+|v|^2/\bigl(t+\sqrt{t^2-|v|^2}\bigr)$.

## Depends on

- [Spherical mean](spherical-mean.md)

## Proof depends on

- [Surface measure on the graph of a C¹ function](../../../../../MeasureTheory/geometric-measure-theory/euclidean-hausdorff-measure/surface-measure-on-the-graph-of-a-c1-function.md), for the hemisphere $\theta\cdot\omega<0$ of the unit sphere
- [Lebesgue measure of a preimage under scaling](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-preimage-under-scaling.md), in each of two orthonormal coordinates of the plane $\omega^\perp$, for the factor $t^{-2}$ under $v=tw$

## Expansion

Compare the formula with the treatment of the three-dimensional wave equation by spherical means in the section cited below.

## Related topics

- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md), where $tM_tg$ is the solution with initial velocity $g$ and zero initial displacement
- [The first finite-radius correction to the plane Radon profile of a three-dimensional wave](../../../../harmonic-analysis/integral-transforms/radon-transform/first-correction-to-the-wave-radiation-field.md)

## Sources

- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19, American Mathematical Society, 2010, §2.4.1 (not read; unverified): background, for the solution of the wave equation by spherical means.
- The formula and its proof are derived here.
