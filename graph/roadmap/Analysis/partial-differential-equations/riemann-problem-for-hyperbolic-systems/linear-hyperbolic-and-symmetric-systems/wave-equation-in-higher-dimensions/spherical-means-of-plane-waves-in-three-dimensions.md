# Spherical means of plane waves in three dimensions

Let $\sigma$ be surface measure on the unit sphere $S^2\subset\mathbb R^3$, so that $\sigma(S^2)=4\pi$. For every $\zeta\in\mathbb R^3$ and every real $\rho$,

$$
\frac1{4\pi}\int_{S^2}e^{i\rho\,\omega\cdot\zeta}\,d\sigma(\omega)=
\begin{cases}\dfrac{\sin(\rho|\zeta|)}{\rho|\zeta|},&\rho|\zeta|\ne0,\\[4pt] 1,&\rho|\zeta|=0.\end{cases}
$$

Equivalently, the spherical mean of the plane wave $e_\zeta(z)=e^{iz\cdot\zeta}$ with centre $x$ and parameter $\rho$ is $M_\rho e_\zeta(x)=e^{ix\cdot\zeta}\,\sin(\rho|\zeta|)/(\rho|\zeta|)$, read as $e^{ix\cdot\zeta}$ when $\rho|\zeta|=0$.

## Depends on

- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [Unit sphere in Euclidean space](../../../../../Topology/manifolds-geometric-topology/annulus-theorem/sph.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Spherical mean](spherical-mean.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [An isometry preserves the measure of every image](../../../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/measure-of-an-isometric-image.md): surface measure, a Hausdorff measure, is invariant under orthogonal maps, so a rotation taking $\zeta$ to $|\zeta|e_3$ does not change the integral.
- [Hausdorff measure on an embedded C¹ submanifold](../../../../../MeasureTheory/geometric-measure-theory/euclidean-hausdorff-measure/hausdorff-measure-on-an-embedded-c1-submanifold.md): in the spherical chart $(\varphi,\theta)\mapsto(\sin\varphi\cos\theta,\sin\varphi\sin\theta,\cos\varphi)$ on $(0,\pi)\times(0,2\pi)$ the area density is $\sin\varphi$.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the substitution $s=\cos\varphi$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): $\int_{-1}^1e^{i\lambda s}\,ds=2\sin\lambda/\lambda$ for $\lambda\ne0$.

## Expansion

- Formalize the identity, derived here.

## Sources

- Derived here.
