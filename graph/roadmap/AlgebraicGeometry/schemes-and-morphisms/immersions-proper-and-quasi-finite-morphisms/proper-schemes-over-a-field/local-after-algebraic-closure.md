# Locality of global sections after extension to an algebraic closure

Let $k$ be a field with algebraic closure $\bar k$. Suppose that $X$ is a proper,
geometrically connected $k$-scheme and set $A=H^0(X,\mathcal O_X)$. Then
$A\otimes_k\bar k$ is a local ring of Krull dimension zero.

## Depends on

- [Proper morphisms](../proper-scheme-morphisms.md)
- [Geometrically connected morphisms](geometrically-connected-morphisms.md)
- [Scalars on global sections](../../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/global-scalar-map.md)
- [Algebraic closures](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Local rings](../../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)
- [Krull dimension](../../../../RingTheory/local-rings/krull-dimension/krull-dimension.md)

## Proof depends on

- [Flat base change for sections](flat-base-change-for-sections.md), for the identification
  $A\otimes_k\bar k\simeq H^0(X_{\bar k},\mathcal O_{X_{\bar k}})$, where
  $A=H^0(X,\mathcal O_X)$ and $X_{\bar k}=X\times_k\operatorname{Spec}\bar k$.
- [Artinian local factors indexed by connected components](artinian-local-factors.md),
  applied over $\bar k$.
- [Prime ideals in an Artinian ring are maximal](../../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-prime-maximal.md)

## Sources

- The Stacks Project, online edition of 19 December 2026, [Lemma 33.9.3, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG),
  proof of (5), the assertion about the ring before passing to its spectrum (not read; unverified)
- Mathlib, [properness of the second projection under base change](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Proper.lean#L80).
