# Angular Fourier transform of a positive-definite matrix Gaussian

Use the angular Fourier transform $\widehat f(k)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-ik\cdot x}f(x)\,dx$ with ordinary Lebesgue volume. Let $A$ be a real symmetric $n\times n$ matrix such that $x^{\mathsf T}Ax>0$ for every nonzero $x\in\mathbb R^n$. For $f_A(x)=\exp(-x^{\mathsf T}Ax/2)$ one has, for every $k\in\mathbb R^n$,

$$
 \widehat f_A(k)=\frac{1}{\sqrt{\det A}}\exp\!\left(-\frac{k^{\mathsf T}A^{-1}k}{2}\right).
$$

Here $A^{-1}$ is the inverse matrix and the square root of the determinant is positive.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier integral at an inverse continuous character](../../continuous-character-fourier-integrals/fourier-integral.md): use the inverse of the angular character and the stated scalar normalization.
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)

## Proof depends on

- [Gaussian integral under an imaginary shift](gaussian-integral-under-an-imaginary-shift.md): completing the square and scaling yield the one-dimensional formula (11.24).
- [Eigenvector basis equation with real eigenvalues](../../../inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/apply-eigenvector-basis-real.md): in an orthonormal eigenbasis the quadratic form has positive diagonal entries.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): rotate space and frequency together; the absolute Jacobian of an orthogonal matrix is one.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): the diagonal-coordinate integral factors into one-dimensional Gaussian transforms.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=16), §11.5, Proposition 11.26, (11.22)–(11.26), printed pp. 302–304; Definition 11.24, (11.18), p. 301.
- Pinned Mathlib: [spectral theorem and determinant product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L143), `Matrix.IsHermitian.spectral_theorem` and `Matrix.IsHermitian.det_eq_prod_eigenvalues` (lines 143 and 193), applied to the real symmetric matrix.

## Related topics

- [Fourier transform of a Gaussian on a real inner product space](../gaussian-fourier-transform.md): the input has a scalar quadratic coefficient and the transform uses cycles per unit length.
- [Char Fun eq of is Gaussian](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md): for a centered Gaussian probability law the exponent instead uses its covariance matrix.
