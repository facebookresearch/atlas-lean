# Categorical images

Let f:X → Y factor through a monomorphism m:I → Y. An image structure on this factorisation gives, for each factorisation of f through another monomorphism n:J → Y, a map h:I → J such that n ∘ h = m.

## Idea

The image is compared with other monomorphisms through which the arrow factors. A comparison respecting the inclusion is unique because the competing inclusion is monic.

## Statements

- [The universal mono factorisation](the-universal-mono-factorisation.md) — `CategoryTheory.Limits.IsImage`.

## In Mathlib

- [The comparison for preservation of an image](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Images.lean#L44 "CategoryTheory.PreservesImage.iso")
- [For type-valued functors, the image of a natural transformation is its pointwise range](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/FunctorCategory/Shapes/Images.lean#L35 "CategoryTheory.FunctorToTypes.monoFactorisationIsImage")
