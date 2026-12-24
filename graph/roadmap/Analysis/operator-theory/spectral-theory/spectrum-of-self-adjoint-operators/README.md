# Spectrum of self-adjoint operators

## Spectral measures and spectral types

- [Reducing subspace of a partially defined operator](reducing-subspace-of-a-partially-defined-operator.md)
- [Spectral projections of a real Borel multiplier](spectral-projections-of-a-real-multiplier.md)
- [Coefficient measures of coordinate multiplication](coefficient-measures-of-coordinate-multiplication.md)
- [Maximal spectral vectors and measures](maximal-spectral-vectors.md)
- [Existence of a maximal spectral vector](existence-of-a-maximal-spectral-vector.md)
- [Absolutely continuous, singular continuous and pure point spectral subspaces](spectral-subspaces-of-the-three-measure-types.md)
- [Spectral type decomposition of coordinate multiplication](spectral-type-decomposition-of-coordinate-multiplication.md)
- [Orthogonal decomposition by spectral type](orthogonal-decomposition-by-spectral-type.md)

## Spectral bounds and essential spectrum

- [Spectrum of an accretive operator has nonnegative real part](spectrum-re-nonneg-of-re-apply-inner-sel.md)
- [Positivity iff spectrum nonnegative](positive-iff-spectrum-nonneg.md)
- [Rayleigh quotient of a shifted operator](rayleigh-quotient-algebra-map-sub.md)
- [Spectrum bounds over nonzero vectors](self-adjoint-spectrum-subset-icc-nonzero.md)
- [Spectrum bounds over all vectors](self-adjoint-spectrum-subset-icc.md)
- [Weakly null approximate eigenvectors and the essential spectrum](mem-essential-spectrum-of-singular-seque.md)
- [Orthonormal approximate eigenvectors for a normal operator](exists-orthonormal-approximate-eigenvect.md)
- [Weyl's criterion for the essential spectrum](mem-essential-spectrum-iff-exists-singul.md)
- [Singular sequences and the essential spectrum](mem-essential-spectrum-tfae.md)
- [Time averages of Heisenberg operators](time-averages-of-heisenberg-operators/README.md)
- [Free-band rigidity for a whole-line discrete Schrödinger operator](free-band-rigidity-for-a-discrete-schrodinger-operator.md)
- [Polynomials in self-adjoint tensor factors](polynomials-in-self-adjoint-tensor-factors/README.md)
- [Spectral projections at continuity points](spectral-projections-at-continuity-points/README.md)
- [The spectrum of a self-adjoint operator from its interval projections](the-spectrum-from-projections-of-open-intervals.md)
- [Negative modes for equal Robin parameters](negative-modes-for-equal-robin-parameters/README.md)
- [Subordinacy and Weyl boundary values](subordinacy-and-weyl-boundary-values/README.md)

## Half-line differential operators

- [Boundary angle on the free half-line](boundary-angle-on-the-free-half-line/README.md)
- [Periodic interval band edges](periodic-interval-band-edges-and-zeros/README.md)

## Examples for the singular-sequence criterion

A rank-one orthogonal projection on an infinite-dimensional complex Hilbert space has two isolated eigenvalues: $1$ is simple and $0$ has infinite multiplicity. Only $0$ belongs to the [essential spectrum](../../compact-and-fredholm/essential-spectrum/essential-spectrum.md). Repeating a unit eigenvector for $1$ meets the [ordinary approximate-eigenvector criterion](../approximate-point-spectrum/mem-spectrum-iff-is-approximate-eigenval-2.md), but the sequence does not converge weakly to zero.

Outside the self-adjoint case, consider the isometry $S e_n=e_{2n}$ on complex $\ell^2(\{1,2,\ldots\})$ with standard basis $(e_n)$. Zero is not an [approximate eigenvalue](../approximate-point-spectrum/is-approximate-eigenvalue.md) of $S$, yet its class [modulo compact operators](../../compact-and-fredholm/essential-spectrum/not-mem-essential-spectrum-iff-is-unit.md) has no right inverse.

For [invariance under compact perturbations](../../compact-and-fredholm/essential-spectrum/essential-spectrum-add-compact.md), two useful facts are that [finite-rank operators are compact](../spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md) and [compact operators send weakly null sequences to norm-null sequences](../../compact-and-fredholm/complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md).

## Sources

For the singular-sequence criterion:

- Frédéric Paulin, *Compléments de théorie spectrale et d'analyse harmonique* (2018–2019), §1.6, Proposition 1.48 and Lemma 1.49, pp.58–60 (the no-convergent-subsequence criterion and the discrete spectrum), E.42(3–4), p.143 and its solution, pp.179–180 (weak-null criterion). These passages use sequence definitions, not the Calkin quotient.
- P. A. Fillmore, J. G. Stampfli and J. P. Williams, *On the essential numerical range, the essential spectrum, and a problem of Halmos*, §1, Corollary 1 (Atkinson's theorem), p.181: a bounded operator is Fredholm (closed range, finite-dimensional kernel and cokernel) exactly when its class modulo compact operators is invertible. Their standing hypothesis is a separable infinite-dimensional complex Hilbert space; their Theorem 1.1(7) tests only a **left** inverse. For arbitrary Hilbert spaces see Yuguang Bai, *Fredholm Operators and Atkinson’s Theorem*, Proposition 1 and Theorem 3: a bounded $A$ is Fredholm exactly when some bounded $B$ makes both $BA-I$ and $AB-I$ compact.
