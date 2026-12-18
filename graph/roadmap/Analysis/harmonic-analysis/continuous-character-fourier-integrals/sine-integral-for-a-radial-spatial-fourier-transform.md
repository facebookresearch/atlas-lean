# Sine integral for a radial spatial Fourier transform

Let $f:[0,\infty)\to\mathbb C$ be measurable, put $u(x)=f(|x|)$ on $\mathbb R^3$, and suppose $\int_0^\infty |f(r)|r^2\,dr<\infty$. Use angular frequency and the forward normalization $\widehat u(\xi)=(2\pi)^{-3}\int_{\mathbb R^3} e^{-i\xi\cdot x}u(x)\,dx$. The transform is radial. For $k=|\xi|>0$,

$$\widehat u(\xi)=\frac{1}{2\pi^2k}\int_0^\infty rf(r)\sin(kr)\,dr.$$

The quotient is evaluated only at nonzero frequency.

## Depends on

- [Conjugate-character scalar formula of the Fourier integral](fourier-integral-apply.md): use the character $x\mapsto e^{i\xi\cdot x}$, with the forward scalar factor $(2\pi)^{-3}$.
- [Euclidean three-space](../../potential-theory/harmonic-extension-to-a-half-space/r3.md): the radius is the Euclidean norm and the Fourier phase uses the Euclidean inner product.
- [Radial function](../fourier-transform/linear-programming-and-fourier-interpolation/fourier-interpolation-in-dimensions-8-and-24/radial.md): the transform is constant on each sphere centered at the origin.
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md): measurability of the radial profile on the nonnegative half-line.
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): the spatial Fourier integral uses three-dimensional Lebesgue volume.

## Proof depends on

- [Fourier transforms under an invertible linear change of variables](../fourier-transform/fourier-transform-of-dilations/fourier-transforms-under-an-invertible-linear-change.md): for an orthogonal $Q$, $|\det Q|=1$ and $(Q^{-1})^*=Q$. Since $u\circ Q=u$, the transform at $Q\xi$ equals that at $\xi$. The constant relating the two forward normalizations multiplies both sides. Choose $Q\xi=(0,0,k)$.
- [Change of variables to spherical coordinates](../../real-functions/multivariable-calculus/integration-in-several-variables/integral-comp-spherical-symm.md): in this frame $\xi\cdot x=kr\cos\varphi$ and the volume factor is $r^2\sin\varphi$. The weighted hypothesis makes the absolute integral in these coordinates finite.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): absolute integrability permits integrating first in the two angles. The azimuth contributes $2\pi$.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for $kr>0$, an antiderivative of $e^{-ikr\cos\varphi}\sin\varphi$ is $e^{-ikr\cos\varphi}/(ikr)$. Evaluating at $\pi$ and $0$ gives $2\sin(kr)/(kr)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=200), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.A, Definition 5.2.A.1 with $\kappa=1$ and Remark 5.2.A.1, (5.2.A.1), p. 189; Example 5.2.A.4, its spherical-coordinate calculation and (5.2.A.8), p. 190. The example gives the radiality and sine-integral formula. The weighted integrability hypothesis specifies the ordinary absolutely convergent Fourier integral; it is not a separately stated hypothesis or convergence theorem in the example.
- Pinned Mathlib: [volume preservation by a linear isometry equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean#L148-L156) justifies expressing the integral in a rotated orthonormal frame.
