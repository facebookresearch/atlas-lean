# Morphisms between affine schemes

For commutative rings $R$ and $S$, maps of schemes from $\operatorname{Spec} S$ to $\operatorname{Spec} R$ correspond bijectively to unital ring homomorphisms from $R$ to $S$. The inverse sends a ring map to the induced map of spectra.

## Idea

Pulling back a function reverses the direction of the arrow. On affine schemes the ring of global functions already contains enough information to recover the whole map.

## Statements

- [Morphisms between affine schemes](statement.md) — `AlgebraicGeometry.Spec.homEquiv`.

## In Mathlib

- [Identifying an affine scheme with the spectrum of its global functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/AffineScheme.lean#L65 "AlgebraicGeometry.Scheme.isoSpec")
- [The spectrum functor equips the prime spectrum with its locally ringed space structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Spec.lean#L264 "AlgebraicGeometry.Spec.toLocallyRingedSpace")
- [The global sections of an affine spectrum recover its ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/StructureSheaf.lean#L925 "AlgebraicGeometry.StructureSheaf.globalSectionsIso")
