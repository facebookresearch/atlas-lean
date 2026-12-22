# Angular Fourier multiplier of an integrable convolution kernel

Use complex-valued functions on $\mathbb R$ with Lebesgue measure. For $g\in L^1(\mathbb R)$ use the angular Fourier integral

$$
\widehat g(\omega)=\int_{\mathbb R} g(s)e^{-i\omega s}\,ds.
$$

Let $\mathcal F_2$ be the bounded linear extension to $L^2(\mathbb R)$ of this transform on $L^1(\mathbb R)\cap L^2(\mathbb R)$, with no prefactor. For $h\in L^1(\mathbb R)$ and $u\in L^2(\mathbb R)$, write $h*u$ for the $L^2$ class represented almost everywhere by

$$
(h*u)(t)=\int_{\mathbb R}h(s)u(t-s)\,ds.
$$

Then, for almost every $\omega\in\mathbb R$,

$$
\mathcal F_2(h*u)(\omega)=\widehat h(\omega)\,(\mathcal F_2 u)(\omega).
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Fourier transform in angular frequency](../../wavelets/wavelet-scattering-transform/angular-fourier.md)
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the bounded angular extension.

## Proof depends on

- [Young's inequality for the convolution of an integrable and a square-integrable function on the real line](young-s-inequality-for-l1-and-l2-convolution.md): existence and the $L^2$ bound.
- [Invariance of the Bochner integral under $x \mapsto g - x$](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md): the convolution convention.
- [Invariance of the lower Lebesgue integral under $x \mapsto g - x$](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/lintegral-sub-left-eq-self.md): absolute integrability.
- [Almost everywhere strong measurability of the convolution integrand at a point](../../../../MeasureTheory/integration/convolution/aestrongly-measurable-convolution-integrand-swap-snd.md): measurability of the integrand.
- [Integrability of a bilinear convolution](../../../../MeasureTheory/integration/convolution/integrability-of-a-bilinear-convolution.md): $L^1$ integrability of the output.
- [Convolution theorem](../convolution-theorem.md): the integral transform identity.
- [Riemann–Lebesgue lemma on $\mathbb R^n$](../../../function-spaces/fourier-sobolev-spaces/riemann-lebesgue-on-euclidean-space.md): boundedness of the symbol.
- [Multiplication operator on $L^2$](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): continuity of the multiplier.
- [Simple functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md): density of the test class.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): uniqueness of the continuous extension.

## Sources

- M. Haase, *Lectures on Functional Calculus*, Kiel University, 21st International Internet Seminar, final version of 19 March 2018, §11.2, Theorem 11.3, (11.2), pp. 191–192, and §A.9, Theorem A.50, (A.18) and proof, p. 285, with $d=1$, $H=\mathbb C$ and $d\mu(s)=h(s)\,ds$. For this density convention and the integral representative see §5.3, pp. 66–67, and Exercise 5.7, (5.12), p. 74. For the symbol see §5.4, (5.8)–(5.9) and Theorem 5.7(b), pp. 69–71.
