# Poisson’s formula for the two-dimensional wave equation

Let $f\in C^3(\mathbb R^2)$ and $g\in C^2(\mathbb R^2)$. For $x\in\mathbb R^2$ and $t\in\mathbb R$, integrate over the unit disk $D=\{z\in\mathbb R^2:|z|<1\}$ with ordinary area $dz$:

$$
 u(t,x)=\frac{1}{2\pi}\frac{\partial}{\partial t}
 \left(t\int_D\frac{f(x+tz)}{\sqrt{1-|z|^2}}\,dz\right)
 +\frac{t}{2\pi}\int_D\frac{g(x+tz)}{\sqrt{1-|z|^2}}\,dz.
$$

This function belongs to $C^2(\mathbb R\times\mathbb R^2)$ and solves $u_{tt}=\Delta_xu$ with $u(0,x)=f(x)$ and $u_t(0,x)=g(x)$.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md)
- [The Euclidean plane](../../../../potential-theory/harmonic-extension-to-a-half-space/r2.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md)
- [Appending a third coordinate](../../../../potential-theory/harmonic-extension-to-a-half-space/point3.md)
- [Surface Measure](../../../../not-yet-classified/sphere-restriction-exponent/surface-measure.md)

## Expansion

- Prove that for $t \ne 0$ the upper hemisphere of radius $|t|$, parametrized by $(u, v) \mapsto (u, v, \sqrt{t^2 - u^2 - v^2})$ over the disk $u^2 + v^2 < t^2$, has surface element $|t|\, (t^2 - u^2 - v^2)^{-1/2}\, du\, dv$ (Driver, 2003, proof of Proposition 33.5, p. 717).

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 1](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=729), UCSD lecture notes, June 9, 2003, §33.4, descent after Proposition 33.4 and Proposition 33.5, pp. 715–717.
