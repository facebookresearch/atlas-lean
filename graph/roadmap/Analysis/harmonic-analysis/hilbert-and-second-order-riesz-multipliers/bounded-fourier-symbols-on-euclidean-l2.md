# Bounded Fourier symbols give translation-invariant operators on Euclidean L²

Write $\mathcal F$ for the unitary angular Fourier transform on complex $L^2(\mathbb R^n)$; on integrable square-integrable functions its kernel is $(2\pi)^{-n/2}e^{-ik\cdot x}$ against ordinary Lebesgue measure. For every $m\in L^\infty(\mathbb R^n)$ the rule

$$T_m f=\mathcal F^{-1}(m\,\mathcal F f)$$

defines a bounded linear operator on $L^2(\mathbb R^n)$. It commutes with every translation $\tau_h f(x)=f(x-h)$; $m$ is its Fourier symbol.

## Depends on

- [Real $n$-space with the Euclidean norm](../../function-spaces/radial-sobolev-embedding/rn.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Fourier integral at an inverse continuous character](../continuous-character-fourier-integrals/fourier-integral.md): take the negative angular phase with the symmetric normalization, extended to square-integrable inputs.
- [Multiplication operator on $L^2$](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/bounded-linear-operator.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): the unitary transform and its inverse preserve the norm; the cycle-frequency normalization gives the same Plancherel identity after rescaling.
- [Norm bound for multiplication operators on L²](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-le.md)
- [Product of multiplication operators](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm-mul.md): in frequency space translation acts by multiplication by $e^{-ik\cdot h}$, so it commutes with multiplication by $m$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §11.9, paragraph before Example 11.41 and Example 11.42, p. 315](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=29), for bounded symbols and translations on $L^2$. Theorem 11.37, p. 312, gives Plancherel. Proposition 11.27, (11.27), p. 304, states the Schwartz translation formula; its proof is posed as an exercise in Exercise 11.13, p. 330.

## Related topics

- [Translation, modulation, and time-frequency shift operators](../time-frequency-representations/time-frequency-shift-operators.md)
