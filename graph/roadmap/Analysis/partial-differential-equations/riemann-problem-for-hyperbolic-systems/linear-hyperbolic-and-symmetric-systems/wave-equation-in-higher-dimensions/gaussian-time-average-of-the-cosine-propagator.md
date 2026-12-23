# Gaussian time average of the cosine propagator

Let $n\ge 2$ be an integer and $h\in L^2(\mathbb R^n)$, with Lebesgue measure and complex scalars. Write $C(s)=\cos(s\sqrt{-\Delta})$ for the unit-speed cosine propagator at wave time $s\in\mathbb R$, where $\Delta=\sum_{j=1}^n\partial_j^2$. For heat time $t>0$, let $H_t$ denote convolution with the heat kernel:

$$
(H_t h)(x)=\frac{1}{(4\pi t)^{n/2}}\int_{\mathbb R^n} e^{-|x-y|^2/(4t)}h(y)\,dy.
$$

Averaging the wave over time with Gaussian weight gives the heat evolution in $L^2(\mathbb R^n)$:

$$
H_t h=\frac{1}{\sqrt{4\pi t}}\int_{\mathbb R}e^{-s^2/(4t)}C(s)h\,ds.
$$

In the $L^2$ inner product with any $g\in L^2(\mathbb R^n)$, the positive-time formula is

$$
\langle H_t h,g\rangle=\frac{1}{\sqrt{\pi t}}\int_0^\infty e^{-s^2/(4t)}\langle C(s)h,g\rangle\,ds.
$$

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Sine and cosine propagators for the free wave equation](sine-and-cosine-wave-propagators.md)
- [Fourier realization of the negative Laplacian](../../../../operator-theory/integral-and-multiplication/free-laplacian/fourier-realization-of-the-negative-laplacian.md)
- [Fundamental solution of the heat equation](../../../parabolic-equations/heat-equation/heat-kernel.md)
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)

## Proof depends on

- [The heat kernel is integrable](../../../parabolic-equations/heat-equation/integrable-heat-kernel.md)
- [Translation, modulation, and time-frequency shift operators](../../../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md): $T_y h=h(\cdot-y)$.
- [A global big-O bound preserves integrability](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/integrability-by-global-norm-comparison/a-global-big-o-bound-preserves-integrability.md): the translates and cosine propagators have norm at most $\|h\|_2$ on the given input.
- [A bounded bilinear pairing preserves the Hölder exponents](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-pairings-of-lp-functions/a-bounded-bilinear-pairing-preserves-the-h-lder.md): products of two $L^2$ functions in frequency space are integrable.
- [Plancherel inner-product identity on $L^2$](../../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Heisenberg commutation relations and Fourier intertwining](../../../../harmonic-analysis/time-frequency-representations/heisenberg-commutation-relations.md): the Fourier action of $T_y$.
- [Fourier transform of a Gaussian on a real inner product space](../../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md): dimensions $1$ and $n$, with angular frequency $\xi$ corresponding to frequency $\xi/(2\pi)$.
- [Passing a continuous linear map through a Bochner integral](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md)
- [Dominated convergence](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): norm continuity of $C(s)h$ in wave time.
- [Invariance of the Bochner integral under $x\mapsto g-x$](../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md): reflection in wave time and the substitution $y\mapsto x-y$ in space.
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- Liangpan Li and Alexander Strohmaier, [*Heat kernel estimates for general boundary problems*](https://doi.org/10.4171/JST/147), Journal of Spectral Theory 6 (2016), 903–919. See arXiv:1604.00784v1, §1, pp. 1 and 3 (free heat kernel and sign convention), and §2.1, proof of Theorem 2.1, first equality in (2.3), p. 5 (whole-line formula), with $V=0$ for free space and $N=1$ for scalar functions.
- Thierry Coulhon and Adam Sikora, [*Gaussian heat kernel upper bounds via the Phragmén-Lindelöf theorem*](https://doi.org/10.1112/plms/pdm050), Proceedings of the London Mathematical Society 96 (2008), 507–544. See arXiv:math/0609429v1, §3.2, proof of Theorem 3.4, (3.8), p. 12 (positive-time pairing formula), with $L=-\Delta$.
- Bruce K. Driver, *Analysis Tools with Applications*, UC San Diego lecture notes, June 9, 2003, Part 2, §47.6.1 (not read; unverified).
