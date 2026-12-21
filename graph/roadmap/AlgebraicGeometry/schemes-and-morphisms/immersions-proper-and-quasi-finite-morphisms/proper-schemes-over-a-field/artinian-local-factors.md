# Artinian local factors indexed by connected components

Let $X$ be a proper scheme over a field $k$. The set $\pi_0(X)$ of connected components
is finite, and there are commutative Artinian local $k$-algebras $A_C$, one for each
$C\in\pi_0(X)$, with a $k$-algebra isomorphism

$$
H^0(X,\mathcal O_X)\simeq\prod_{C\in\pi_0(X)} A_C.
$$

For the empty scheme this is the empty product, the zero ring.

## Depends on

- [Proper morphisms](../proper-scheme-morphisms.md)
- [Scalars on global sections](../../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/global-scalar-map.md)
- [Artinian rings](../../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md)
- [Local rings](../../../../RingTheory/local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [Finite-dimensional global sections](finite-global-sections.md)
- [Finite-dimensional algebras are Artinian](../../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/finite-dimensional-algebra-artinian.md)
- [Decomposition of an Artinian ring into local rings](../../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-product-of-local-rings.md)
- [Connected components and primitive global idempotents](component-idempotents.md)

## Sources

- The Stacks Project, online edition of 19 December 2026, [Lemma 33.9.3(2), Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
  and its proof (not read; unverified)
- The Stacks Project, online edition of 19 December 2026, [Proposition 10.60.7, Tag 00KJ](https://stacks.math.columbia.edu/tag/00KJ),
  (1) to (4), for the ring decomposition (not read; unverified)
- Mathlib, [PrimeSpectrum.toPiLocalizationEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L797-L798),
  for the product of localizations when the prime spectrum is discrete.
