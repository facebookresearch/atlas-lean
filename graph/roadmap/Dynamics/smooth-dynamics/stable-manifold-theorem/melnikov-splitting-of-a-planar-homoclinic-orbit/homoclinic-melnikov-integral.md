# Homoclinic Melnikov integral with a phase shift

Let $\gamma(s)=\Phi(s,a)$ be a nonconstant planar trajectory tending to the same hyperbolic saddle as $s\to-\infty$ and $s\to+\infty$. In the family $\dot x=f(x)+\varepsilon g(\tau,x,\varepsilon)$ with $2\pi$-periodic forcing and $\dot\tau=1$, the homoclinic Melnikov function at $a$ is

$$M_a(t_0)=\int_{-\infty}^{\infty}\exp\!\left(-\int_0^s\operatorname{div} f(\gamma(r))\,dr\right)\det\!\big(f(\gamma(s)),g(s-t_0,\gamma(s),0)\big)\,ds.$$

The outer integral is improper at both ends of orbit time. The exponent uses an oriented integral, also when $s<0$. The columns of the determinant are the unperturbed velocity first and the forcing at parameter zero second; $t_0$ shifts the forcing phase, not the limits of integration.

## Depends on

- [Signed displacement of the unstable and stable branches on a normal line](signed-displacement-of-the-two-branches.md)
- [Maximal MFlow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Divergence of a vector field](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Planar determinant for Hippocrates' lunes](../../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=348), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §13.3, p. 337, (13.20)–(13.22), with the phase convention from p. 335.
