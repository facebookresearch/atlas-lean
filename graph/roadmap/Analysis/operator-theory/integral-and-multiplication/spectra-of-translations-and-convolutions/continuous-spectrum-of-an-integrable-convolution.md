# Continuous spectrum of convolution with an integrable kernel

Let $n\ge1$ and $g\in L^1(\mathbb R^n;\mathbb C)$. Use the angular transform $\widehat g(k)=(2\pi)^{-n/2}\int e^{-ik\cdot x}g(x)\,dx$. On complex $L^2(\mathbb R^n)$ let

$$ (Gf)(x)=(2\pi)^{-n/2}\int_{\mathbb R^n}g(x-y)f(y)\,dy. $$

Suppose every level set $\{k:\widehat g(k)=z\}$ has Lebesgue measure zero, for every $z\in\mathbb C$. Then the spectrum of $G$ is the closure of $\widehat g(\mathbb R^n)$ and consists solely of continuous spectrum. Here a spectral value of a bounded operator $A$ is a complex number $z$ such that $A-zI$ has no bounded inverse. A spectral value is in the continuous spectrum if $A-zI$ is injective with dense range but is not onto.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Fourier integral at an inverse continuous character](../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)
- [Multiplication operator on $L^2$](../multiplication-operators-on-l/lp-mul-clm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/bounded-linear-operator.md)
- [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): the unitary Fourier transform identifies $G$ with multiplication by $\widehat g$, using the same normalization in the convolution as in the Fourier integral.
- [Spectrum of a multiplication operator on L²](../multiplication-operators-on-l/spectrum-lp-mul-clm.md): the symbol is continuous, and every nonempty Euclidean open ball has positive measure. Its essential range therefore equals the closure of its range.
- [Eigenvalues of a multiplication operator on $L^2$](../multiplication-operators-on-l/has-eigenvalue-lp-mul-clm-iff.md): the level-set hypothesis excludes all eigenvalues.
- [Normal operator with trivial kernel has dense range](../../spectral-theory/approximate-point-spectrum/dense-range-of-is-star-normal-of-ker-eq.md): scalar multiplication operators are normal, as are their scalar shifts, so injectivity gives density of the shifted range.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=29), §11.9, Example 11.41 and (11.39), printed p. 315; §11.7, Theorems 11.34–11.35 (Riemann–Lebesgue and convolution), pp. 308–309; §11.8, Theorem 11.37 (Plancherel), p. 312. For continuous spectrum see [Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=5), §9.2, Definitions 9.3–9.4, pp. 218–219.

## Related topics

- [Convolution with an integrable kernel acts on L² as a Fourier multiplier](../../../harmonic-analysis/fourier-transform/convolution-with-an-integrable-kernel-acts-on-l2-as-a-fourier-multiplier.md): the one-dimensional multiplier identity with an unnormalized kernel is not a spectral classification.
