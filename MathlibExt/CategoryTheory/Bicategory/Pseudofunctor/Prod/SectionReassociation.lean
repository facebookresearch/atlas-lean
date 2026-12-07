/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.SectionCoherence

/-!
# Nested fixed product sections

The two fixed factors retain their actual identity arrows and the full
left/right unitor compositors. The equalities include mapId and mapComp.
They use the existing strict unassociation and section coherence APIs.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe wA vA uA wB vB uB wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]

/-- Two fixed left factors reassociate to the same complete pair section. -/
theorem nestedSectR_comp_unassoc (a : A) (b : B) :
    ((Bicategory.Prod.sectR b C).toPseudofunctor.comp
        (Bicategory.Prod.sectR a (B × C)).toPseudofunctor).comp
        (Pseudofunctor.unassoc A B C) =
      (Bicategory.Prod.sectR (a, b) C).toPseudofunctor := by
  rw [Pseudofunctor.comp_assoc, Pseudofunctor.sectR_comp_unassoc]
  refine Pseudofunctor.ext' rfl
    (fun c => heq_of_eq (Iso.ext ?_))
    (fun m n => heq_of_eq (Iso.ext ?_))
  · apply Prod.ext
    · apply Prod.ext
      · change 𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) = 𝟙 (𝟙 a)
        exact Category.id_comp _
      · change 𝟙 (𝟙 b) ≫ 𝟙 (𝟙 b) = 𝟙 (𝟙 b)
        exact Category.id_comp _
    · change 𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c) = 𝟙 (𝟙 c)
      exact Category.id_comp _
  · apply Prod.ext
    · apply Prod.ext
      · change 𝟙 (𝟙 a) ≫ (ρ_ (𝟙 a)).inv = (ρ_ (𝟙 a)).inv
        exact Category.id_comp _
      · change (ρ_ (𝟙 b)).inv ≫ 𝟙 ((𝟙 b) ≫ (𝟙 b)) = (ρ_ (𝟙 b)).inv
        exact Category.comp_id _
    · change 𝟙 (m ≫ n) ≫ 𝟙 (m ≫ n) = 𝟙 (m ≫ n)
      exact Category.id_comp _

/-- Two fixed right factors form the same complete right-associated pair section. -/
theorem nestedSectL_comp_prodMap (b : B) (c : C) :
    (Bicategory.Prod.sectL A b).toPseudofunctor.comp
        ((Pseudofunctor.id A).prodMap (Bicategory.Prod.sectL B c).toPseudofunctor) =
      (Bicategory.Prod.sectL A (b, c)).toPseudofunctor := by
  refine Pseudofunctor.ext' rfl
    (fun a => heq_of_eq (Iso.ext ?_))
    (fun m n => heq_of_eq (Iso.ext ?_))
  · apply Prod.ext
    · change 𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) = 𝟙 (𝟙 a)
      exact Category.id_comp _
    · apply Prod.ext
      · change 𝟙 (𝟙 b) ≫ 𝟙 (𝟙 b) = 𝟙 (𝟙 b)
        exact Category.id_comp _
      · change 𝟙 (𝟙 c) ≫ 𝟙 (𝟙 c) = 𝟙 (𝟙 c)
        exact Category.id_comp _
  · apply Prod.ext
    · change 𝟙 (m ≫ n) ≫ 𝟙 (m ≫ n) = 𝟙 (m ≫ n)
      exact Category.id_comp _
    · apply Prod.ext
      · change (λ_ (𝟙 b)).inv ≫ 𝟙 ((𝟙 b) ≫ (𝟙 b)) = (λ_ (𝟙 b)).inv
        exact Category.comp_id _
      · change 𝟙 (𝟙 c) ≫ (λ_ (𝟙 c)).inv = (λ_ (𝟙 c)).inv
        exact Category.id_comp _

end CategoryTheory.Pseudofunctor
