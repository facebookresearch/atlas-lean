# Spherical means centred on a plane vanish exactly for odd Schwartz functions

Let $h\colon\mathbb R^3\to\mathbb C$ be a Schwartz function and write points as $(x',y)$ with $x'\in\mathbb R^2$, $y\in\mathbb R$. Let $M_rh$ be the spherical mean of $h$ with parameter $r$. Then

$$
M_rh(x',0)=0\qquad\text{for every }x'\in\mathbb R^2\text{ and every }r>0
$$

if and only if $h$ is odd about the plane $y=0$, that is, $h(x',-y)=-h(x',y)$ for all $x'$ and $y$. Applied to the even part $[h(x',y)+h(x',-y)]/2$ and the odd part, this says that the means centred on the plane, for all radii, depend only on the even part, and that they determine it.

## Depends on

- [Schwartz functions and their seminorm topology](../../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Spherical mean](spherical-mean.md)
- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)

## Proof depends on

- [An isometry preserves the measure of every image](../../../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/measure-of-an-isometric-image.md): surface measure is invariant under the reflection $(x',y)\mapsto(x',-y)$, so for odd $h$ the means centred on the plane are their own negatives.
- [Schwartz pullback by a linear homeomorphism](../../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/smooth-multiple-and-cone-point-asymptotics/cone-point-asymptotics/schwartz-pullback-by-a-linear-homeomorphism.md): $h$ composed with the reflection is Schwartz, so the even and odd parts of $h$ are Schwartz.
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): writes $h$ through its Fourier transform, which is integrable.
- [Monomial bounds for the Fourier transform of a Schwartz function](../../../../harmonic-analysis/continuous-character-fourier-integrals/monomial-bounds-for-fourier-transforms-of-schwartz-functions.md): the Fourier transform of a Schwartz function decays faster than any power.
- [Fourier transforms under an invertible linear change of variables](../../../../harmonic-analysis/fourier-transform/fourier-transform-of-dilations/fourier-transforms-under-an-invertible-linear-change.md): the reflection commutes with the Fourier transform, so an even function has a transform even in the last variable.
- [Spherical means of plane waves in three dimensions](spherical-means-of-plane-waves-in-three-dimensions.md): the mean of each plane wave.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): exchanges the sphere and frequency integrals.
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): exchanges the sphere, frequency and partial frequency integrals.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): by the plane-wave identity, $j(\lambda)=\sin\lambda/\lambda$ ($j(0)=1$) is a normalized spherical integral of unit-modulus exponentials, so $|j|\le1$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity in the partial frequency of the integrated transform.
- [Integrable functions with vanishing Fourier transform vanish almost everywhere](../../../../../MeasureTheory/measures/signed-measure-fourier-uniqueness/integrable-functions-with-vanishing-fourier-transform.md): in dimensions two and one.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the substitution $s=\sqrt{a^2+\eta^2}$ in a signed integral.
- [Continuous functions equal almost everywhere agree everywhere](../../../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md): continuous functions vanishing almost everywhere vanish.

## Expansion

- Formalize the equivalence, derived here.

## Sources

- Derived here.
