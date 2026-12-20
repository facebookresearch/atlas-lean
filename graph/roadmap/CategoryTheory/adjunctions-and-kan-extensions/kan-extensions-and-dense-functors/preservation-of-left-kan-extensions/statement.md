# Preservation of left Kan extensions

Given F:A → B, L:A → C and G:B → D, G preserves left Kan extensions of F along L if for every left Kan extension K:C → B with comparison α:F ⇒ K ∘ L, the composite G ∘ K, with comparison obtained by applying G to α, is a left Kan extension of G ∘ F along L.

Source: Mathlib, [`CategoryTheory.Functor.PreservesLeftKanExtension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/Preserves.lean#L37 "CategoryTheory.Functor.PreservesLeftKanExtension").
