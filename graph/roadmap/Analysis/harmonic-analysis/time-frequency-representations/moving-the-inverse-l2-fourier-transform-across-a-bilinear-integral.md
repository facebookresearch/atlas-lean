# Moving the inverse $L^2$ Fourier transform across a bilinear integral

Let $\mathcal F_2$ and $\mathcal F_2^{-1}$ be the mutually inverse unitary Fourier transforms on $L^2(\mathbb R^n)$ for Lebesgue measure, with phases $e^{-ix\cdot\xi}$ and $e^{ix\cdot\xi}$ and prefactor $(2\pi)^{-n/2}$. For all $a,b\in L^2(\mathbb R^n)$ the products below are integrable and

$$
\int_{\mathbb R^n}(\mathcal F_2^{-1}a)\,b\,dm=\int_{\mathbb R^n}a\,(\mathcal F_2^{-1}b)\,dm,
\qquad
\int_{\mathbb R^n}(\mathcal F_2a)\,b\,dm=\int_{\mathbb R^n}a\,(\mathcal F_2b)\,dm .
$$

No complex conjugate appears: these are bilinear identities.

## Depends on

- [$L^2$ Fourier transforms as limits of integrals over balls](l2-fourier-transforms-as-limits-of-integrals-over-balls.md): the transforms $\mathcal F_2$ and $\mathcal F_2^{-1}$.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [$L^2$ Fourier transforms as limits of integrals over balls](l2-fourier-transforms-as-limits-of-integrals-over-balls.md): $\mathcal F_2$ and $\mathcal F_2^{-1}$ are mutually inverse linear isometries, given as $L^2$ limits of integrals over balls.
- [Polarization identity for a real or complex inner product](../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-polarization-of-the-norm.md): the inner product in terms of norms.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): integrability of the products.
- [Integrating the pointwise inner product](../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md): the $L^2$ inner product as an integral.
- [Passing a continuous linear map through a Bochner integral](../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md): complex conjugation, a continuous real-linear map, passes through the integrals over balls.
- Complex conjugation is an isometry of $L^2(\mathbb R^n)$ (plain text).

## Expansion

- Formalize the bilinear transfer of the $L^2$ Fourier transform.

## Sources

- The result is derived here.
