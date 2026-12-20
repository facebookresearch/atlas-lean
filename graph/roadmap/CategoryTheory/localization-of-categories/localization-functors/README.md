# Localization functors

Let $W$ be a class of arrows in a category $C$. A functor $L:C\to D$ is a localization at $W$ if it sends every arrow of $W$ to an isomorphism and the induced functor from the category obtained by formally inverting $W$ to $D$ is an equivalence.

## Idea

If the chosen class consists only of identities, no new inverses are needed, so the identity functor is a localization. Merely sending the identities to isomorphisms would not by itself characterize this target.

## Statements

- [Localization functors](statement.md) (`CategoryTheory.Functor.IsLocalization`).

## In Mathlib

- [Functors that invert a class of arrows (`IsInvertedBy`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/IsInvertedBy.lean#L34 "CategoryTheory.MorphismProperty.IsInvertedBy")
- [Composing strict localization properties (`comp`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Composition.lean#L37 "CategoryTheory.Localization.StrictUniversalPropertyFixedTarget.comp")
- [The canonical functor into the formal localization (`Q`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Construction.lean#L109 "CategoryTheory.MorphismProperty.Q")
- [Constructing equivalences between localizations (`equivalence`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Equivalence.lean#L44 "CategoryTheory.Localization.equivalence")
- [Choosing a localization with a prescribed hom universe (`HasLocalization`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/HasLocalization.lean#L53 "CategoryTheory.MorphismProperty.HasLocalization")
- [The opposite of a localization functor (`op`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Opposite.lean#L56 "CategoryTheory.Functor.IsLocalization.op")
- [Comparing structured arrows in two models (`structuredArrowEquiv`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/StructuredArrow.lean#L43 "CategoryTheory.Localization.structuredArrowEquiv")
