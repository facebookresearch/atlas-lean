/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.CategoryTheory.Monad.KleisliTriple

namespace CategoryTheory

universe v u

/-- **Kleisli triples and their categories.** An object map, unit and extension satisfying
the three Kleisli laws give a Kleisli category whose objects correspond to the base objects,
whose arrows from `A` to `B` are exactly `A ⟶ T.obj B`, whose identities are `T.unit A`, and whose
composition is `f ≫ T.extend g`. The mono requirement means every component `T.unit A` is monic.
It is a refinement, not an assumption on the category.

The triple and category use the existing `KleisliTriple` and `Kleisli` APIs. The equivalences
identify objects and underlying arrows; `HEq` accounts for the object identification in an
arrow's type.

Source: Eugenio Moggi, *Notions of computation and monads*, Information and Computation
93(1):55–92 (1991), Section 1, Definitions 1.2–1.3; Examples 1.1 and 1.4 explain the computational
interpretation. <https://doi.org/10.1016/0890-5401(91)90052-4> -/
theorem_wanted kleisliCategory_spec (C : Type u) [Category.{v} C]
    (T : KleisliTriple C) :
    ∃ (objects : C ≃ Kleisli T.toMonad)
      (arrows : ∀ A B : C, (objects A ⟶ objects B) ≃ (A ⟶ T.obj B)),
      (∀ A : C, (objects A).of = A) ∧
      (∀ (A B : C) (f : objects A ⟶ objects B), HEq (arrows A B f) f.of) ∧
      (∀ A : C, arrows A A (𝟙 (objects A)) = T.unit A) ∧
      (∀ (A B D : C) (f : objects A ⟶ objects B) (g : objects B ⟶ objects D),
        arrows A D (f ≫ g) = arrows A B f ≫ T.extend (arrows B D g)) ∧
      (T.HasMonoUnit ↔ ∀ A, Mono (T.unit A))

end CategoryTheory
