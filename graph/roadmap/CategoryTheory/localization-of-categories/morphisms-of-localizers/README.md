# Morphisms of localizers

For categories $C,D$ with chosen arrow classes $W,V$, a morphism of localizers consists of a functor $F:C\to D$ and the condition that $F(f)$ belongs to $V$ whenever $f$ belongs to $W$.

## Idea

For complexes, an exact functor that preserves quasi-isomorphisms can be applied to a roof without losing the invertibility of its backwards leg in the derived category. The arrow-class condition is the part that makes this possible.

## Statements

- [Morphisms of localizers](statement.md) (`CategoryTheory.LocalizerMorphism`).

## In Mathlib

- [The induced map between localized hom sets (`homMap`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/HomEquiv.lean#L48 "CategoryTheory.LocalizerMorphism.homMap")
- [Right resolutions of target objects (`RightResolution`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Resolution.lean#L56 "CategoryTheory.LocalizerMorphism.RightResolution")
