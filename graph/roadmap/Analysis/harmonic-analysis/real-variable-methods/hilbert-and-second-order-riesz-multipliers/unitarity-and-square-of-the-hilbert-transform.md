# Unitarity, square and principal-value kernel of the Hilbert transform

On complex $L^2(\mathbb R)$ use the angular Fourier transform with negative phase. Define $H$ by $\widehat{Hf}(k)=i\,\operatorname{sgn}(k)\widehat f(k)$, where the sign is $1$ for $k>0$ and $-1$ for $k<0$ (its value at zero does not affect this operator). Then $H$ is unitary, meaning a surjective linear isometry, and $H^2=-I$. Its convolution kernel is the distribution $-\pi^{-1}\operatorname{pv}(1/x)$. In particular, on a smooth rapidly decreasing test $f$ whose derivatives all decrease rapidly, the kernel acts as

$$ (Hf)(x)=-\frac{1}{\pi}\lim_{\varepsilon\downarrow0}\int_{|y|>\varepsilon}\frac{f(x-y)}{y}\,dy. $$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Fourier integral at an inverse continuous character](../../continuous-character-fourier-integrals/fourier-integral.md): the angular normalization is $(2\pi)^{-1/2}$.
- [Principal Value Pairing](../../../distributions/wavefront-sets-worked-capstone/principal-value-pairing.md)

## Proof depends on

- [Bounded Fourier symbols give translation-invariant operators on Euclidean L²](bounded-fourier-symbols-on-euclidean-l2.md): act by multiplication in the Fourier representation.
- [Plancherel inner-product identity on $L^2$](../../time-frequency-representations/plancherel-inner-product-identity.md): the multiplier has absolute value one almost everywhere, so the transform preserves the norm.
- [Product of multiplication operators](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm-mul.md): the squared symbol equals $-1$ almost everywhere, giving both $H^2=-I$ and an inverse $-H$.
- [Existence of the Cauchy principal value of $\varphi(x)/x$](../../../distributions/cauchy-principal-value-exists.md): use the symmetric principal-value pairing on the real and imaginary parts of a reflected translate of the test.

## Expansion

Attach the Fourier identification of the principal-value kernel used in Example 11.43, p. 316, with the sign and normalization of that example.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=30), §11.9, Example 11.43, p. 316, with the convolution normalization on p. 314; §11.2, Example 11.7, pp. 292–293, for the symmetric principal value.

## Related topics

- [Hilbert transform and Gabor analytic signal](../../../../InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/hilbert-transform-and-analytic-signal.md): the analytic-signal convention uses the negative of this Hilbert transform.
