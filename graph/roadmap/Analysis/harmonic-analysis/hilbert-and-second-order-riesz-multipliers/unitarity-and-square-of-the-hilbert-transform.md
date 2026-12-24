# Unitarity, square and principal-value kernel of the Hilbert transform

On complex $L^2(\mathbb R)$ use the angular Fourier transform with negative phase. Define $H$ by $\widehat{Hf}(k)=i\,\operatorname{sgn}(k)\widehat f(k)$, where the sign is $1$ for $k>0$ and $-1$ for $k<0$ (its value at zero does not affect this operator). Then $H$ is unitary, meaning a surjective linear isometry, and $H^2=-I$. Its convolution kernel is the distribution $-\pi^{-1}\operatorname{pv}(1/x)$. In particular, on a smooth rapidly decreasing test $f$ whose derivatives all decrease rapidly, the kernel acts as

$$ (Hf)(x)=-\frac{1}{\pi}\lim_{\varepsilon\downarrow0}\int_{|y|>\varepsilon}\frac{f(x-y)}{y}\,dy. $$

## Depends on

- [Fourier multiplier on its maximal $L^2$ domain](../../operator-theory/integral-and-multiplication/free-laplacian/fourier-multiplier-on-its-maximal-domain.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md): the angular normalization is $(2\pi)^{-1/2}$.
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Schwartz functions and their seminorm topology](../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Tempered distribution](../../distributions/tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Principal Value Pairing](../../distributions/wavefront-sets-worked-capstone/principal-value-pairing.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Bounded Fourier symbols give translation-invariant operators on Euclidean L²](bounded-fourier-symbols-on-euclidean-l2.md)
- [Product of multiplication operators](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm-mul.md)
- [Multiplication operators with almost everywhere equal multipliers coincide](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm-congr-ae.md)
- [Multiplication by a constant function on $L^2$](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm-const-apply.md)
- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md)
- [Almost everywhere bound for a multiplication operator](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md)
- [A function has a right inverse if and only if it is surjective](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/right-inverse-iff-onto.md)
- [Existence of the Cauchy principal value of $\varphi(x)/x$](../../distributions/cauchy-principal-value-exists.md)
- [Sokhotski–Plemelj identity and Fourier transforms](../../distributions/wavefront-sets-worked-capstone/sokhotski-plemelj-identity-and-fourier-transform.md): the transform of the principal value in the unnormalised angular convention.
- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md)
- [Translation, modulation, and time-frequency shift operators](../time-frequency-representations/time-frequency-shift-operators.md)
- [Time-shift rule for the angular Fourier transform](../../control-theory/transfer-functions-and-feedback/signals-and-linear-systems/fourier-angular-shift.md)
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md)
- [Agreement of the $L^2$ Fourier transform with the Fourier integral on $L^1\cap L^2$](../fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md)

## Expansion

Separate the following three results for the Hilbert transform on the line:

1. The operator identity $H^2=-I$ on complex $L^2(\mathbb R)$.
2. Unitarity on that space, including surjectivity.
3. The principal-value convolution kernel and its action on Schwartz functions in the stated angular Fourier convention.

## Sources

- Symbol, unitarity, square and convolution formula: J. K. Hunter and B. Nachtergaele, *Applied Analysis* (World Scientific, 2001, §11.9, Example 11.43, p. 316, and the convolution convention on p. 314) (not read; unverified).
- Principal value and convolution with a Schwartz function: *Applied Analysis* (Example 11.7, pp. 292–293, and §11.3, p. 298) (not read; unverified).
- Inverse-transform exercise: *Applied Analysis* (Exercise 11.22, p. 331) (not read; unverified).

## Related topics

- [Hilbert transform and Gabor analytic signal](../../../InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/hilbert-transform-and-analytic-signal.md): the analytic-signal convention uses the negative of this Hilbert transform.
