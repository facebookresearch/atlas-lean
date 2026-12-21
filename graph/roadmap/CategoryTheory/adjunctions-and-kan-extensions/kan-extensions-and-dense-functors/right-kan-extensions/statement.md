# Right Kan extensions

Given L:C → D, F:C → H and K:D → H with α:K ∘ L ⇒ F, K is a right Kan extension with comparison α if the pair is terminal among right extensions. For every G:D → H with β:G ∘ L ⇒ F there is a unique transformation γ:G ⇒ K such that composing γ restricted along L with α gives β.

Source: Mathlib, [`CategoryTheory.Functor.IsRightKanExtension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/Basic.lean#L75 "CategoryTheory.Functor.IsRightKanExtension").
