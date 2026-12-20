# Continuous spectrum of convolution with an integrable kernel

Let $n\ge1$ and $g\in L^1(\mathbb R^n;\mathbb C)$. Use the angular transform $\widehat g(k)=(2\pi)^{-n/2}\int e^{-ik\cdot x}g(x)\,dx$. On complex $L^2(\mathbb R^n)$ let the following formula hold for almost every $x$:

$$ (Gf)(x)=(2\pi)^{-n/2}\int_{\mathbb R^n}g(x-y)f(y)\,dy. $$

Suppose every level set $\{k:\widehat g(k)=z\}$ has Lebesgue measure zero, for every $z\in\mathbb C$. Then the spectrum of $G$ is the closure of $\widehat g(\mathbb R^n)$ and consists solely of continuous spectrum. Here a spectral value of a bounded operator $A$ is a complex number $z$ such that $A-zI$ has no bounded inverse. A spectral value is in the continuous spectrum if $A-zI$ is injective with dense range but is not onto.

## Depends on

- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Fourier integral at an inverse continuous character](../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)
- [Multiplication operator on $L^2$](../multiplication-operators-on-l/lp-mul-clm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): the unitary transform transports the multiplication representation to the convolution operator.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for $k_j\to k$ the Fourier integrands converge pointwise and are dominated by $(2\pi)^{-n/2}|g|$, so the symbol is continuous, as used in Example 11.41.
- [Spectrum of a multiplication operator on L²](../multiplication-operators-on-l/spectrum-lp-mul-clm.md): the symbol is continuous, and every nonempty Euclidean open ball has positive measure. Its essential range therefore equals the closure of its range.
- [Eigenvalues of a multiplication operator on $L^2$](../multiplication-operators-on-l/has-eigenvalue-lp-mul-clm-iff.md): the level-set hypothesis excludes all eigenvalues.
- [Normal operator with trivial kernel has dense range](../../spectral-theory/approximate-point-spectrum/dense-range-of-is-star-normal-of-ker-eq.md): scalar multiplication operators are normal, as are their scalar shifts, so injectivity gives density of the shifted range.

## Expansion

Attach the mixed $L^1$–$L^2$ convolution bound needed for a density proof of the representation stated in Example 11.41; Theorem 11.35 concerns two integrable inputs and Theorem 11.37 gives Plancherel.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §11.9, Example 11.41, (11.39), p. 315](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=29), states the normalized multiplier representation on $L^2$ and the spectral conclusion. [Theorems 11.34–11.35, pp. 308–309](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=22), give symbol continuity and the convolution formula for two $L^1$ functions; [Theorem 11.37, p. 312](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=26), gives unitarity on $L^2$. See [Definitions 9.3–9.4, pp. 218–219](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=4), for the spectral terminology.
- Pinned Mathlib gives the [convolution identity for two integrable functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/Convolution.lean#L120-L123) in its cycle-frequency convention and the [Fourier isometry equivalence on $L^2$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/LpSpace.lean#L49). These are not a mixed-exponent convolution bound or a spectral classification.
- S. Dyatlov, [*Lecture notes for 18.155*, §12.1.4, Lemma 12.10 and Remark 12.11, p. 144](https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=144), for the $L^2$–$L^1$ Young bound on ordinary convolution. The lemma adds square integrability of the kernel to give convergence at every point; the remark states that condition is unnecessary for the norm bound. Here only the almost-everywhere convolution is asserted, with the additional normalization in (11.39).

## Related topics

- [Convolution with an integrable kernel acts on L² as a Fourier multiplier](../../../harmonic-analysis/fourier-transform/convolution-operators-with-integrable-kernels/convolution-with-an-integrable-kernel-acts-on-l2-as-a-fourier-multiplier.md): the one-dimensional multiplier identity with an unnormalized kernel is not a spectral classification.
