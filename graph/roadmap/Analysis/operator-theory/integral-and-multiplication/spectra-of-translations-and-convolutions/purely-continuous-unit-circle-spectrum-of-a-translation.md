# A nonzero Euclidean translation has purely continuous unit-circle spectrum

Let $n\ge1$ and $0\ne h\in\mathbb R^n$. On complex $L^2(\mathbb R^n)$ with Lebesgue measure, translate by $(\tau_h f)(x)=f(x-h)$. Its Fourier multiplier in angular frequency is $k\mapsto e^{-ik\cdot h}$. The spectrum of $\tau_h$ is the entire unit circle $\{z\in\mathbb C:|z|=1\}$, and every point of that circle belongs to its continuous spectrum. Here a spectral value of a bounded operator $A$ is a complex number $z$ such that $A-zI$ has no bounded inverse. A spectral value is in the continuous spectrum if $A-zI$ is injective with dense range but is not onto.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Fourier integral at an inverse continuous character](../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md)

## Proof depends on

- [Translation, modulation, and time-frequency shift operators](../../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md): these translations are unitary.
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): on Schwartz functions substitute $y=x-h$ in the Fourier integral to obtain the factor $e^{-ik\cdot h}$. Density and boundedness extend that identity to $L^2$; unitarity of the transform gives conjugacy.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): translation by $h$ preserves Lebesgue measure and has Jacobian determinant one.
- [Spectrum of a multiplication operator on L²](../multiplication-operators-on-l/spectrum-lp-mul-clm.md): the phase takes every circle value and the inverse image of each neighborhood of such a value contains an open ball.
- [Eigenvalues of a multiplication operator on $L^2$](../multiplication-operators-on-l/has-eigenvalue-lp-mul-clm-iff.md): for fixed phase its fiber is a countable union of affine hyperplanes perpendicular to the nonzero vector $h$. Each is Lebesgue null, so there is no eigenvalue.
- [Normal operator with trivial kernel has dense range](../../spectral-theory/approximate-point-spectrum/dense-range-of-is-star-normal-of-ker-eq.md): shifting the normal multiplication operator by a scalar preserves normality and its injective shifts have dense range.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §11.9, Example 11.42, p. 315](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=29), states the symbol and spectrum for nonzero translation. [Proposition 11.27, (11.27), p. 304](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=18), states the Schwartz translation identity; its proof is posed as an exercise in §11.14, Exercise 11.13, p. 330. Theorem 11.37, p. 312, gives Plancherel; [Definitions 9.3–9.4, pp. 218–219](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=4), give the spectral terminology.
- [Nullity of proper affine subspaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L199), and [invariance of spectrum under conjugation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Spectrum/Basic.lean#L455), in pinned Mathlib.
- Pinned Mathlib: [Fourier translation identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FourierTransform.lean#L105-L109) (take displacement $-h$) and [the unitary transform on L²](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/LpSpace.lean#L49).

## Related topics

- [Plane waves as translation eigenvectors in tempered distributions](plane-waves-as-translation-eigenvectors.md): the plane-wave eigenvectors belong to the distribution space, not to this Hilbert space.
- [Spectrum of the bilateral shift](../../shift-toeplitz-hankel/bilateral-shift/spectrum-bilateral-shift-clm.md): the discrete bilateral shift has the same spectral set on a different space.
