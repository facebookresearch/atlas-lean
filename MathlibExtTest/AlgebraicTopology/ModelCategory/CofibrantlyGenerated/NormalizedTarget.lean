/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGenerated.Equivalence

/-! Regression: the literal normalized family is not its isomorphism closure. -/

set_option autoImplicit false

open CategoryTheory MorphismProperty
open HomotopicalAlgebra.CofibrantGenerationData.Equivalence

universe uC vC uD vD

example {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (e : C ≌ D) (P : MorphismProperty D) :
    normalizedTarget e P = P ⊔ (P.strictMap e.inverse).strictMap e.functor := rfl

example :
    let flip := (show Bool ≃ Bool from ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩).toIso
    let P : MorphismProperty (Type) := ofHoms (fun _ : Unit => 𝟙 Bool)
    let N := normalizedTarget (CategoryTheory.Equivalence.refl (C := Type)) P
    N (𝟙 Bool) ∧ ¬ N flip.hom ∧ N.isoClosure flip.hom := by
  intro flip P N
  have hNorm : N = P := by
    change P ⊔ (P.strictMap (𝟭 _)).strictMap (𝟭 _) = P
    simp only [strictMap_id, sup_idem]
  rw [hNorm]
  have hNot : ¬ P flip.hom := by
    intro h
    have ⟨_, hArrow⟩ := (ofHoms_iff (fun _ : Unit => 𝟙 Bool) flip.hom).mp h
    have ⟨hLeft, hRight, hMap⟩ := (Arrow.mk_eq_mk_iff flip.hom (𝟙 Bool)).mp hArrow
    have hEqual : flip.hom = 𝟙 Bool := by
      cases hLeft
      cases hRight
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hMap
    have hFalse := congrArg (fun f : Bool ⟶ Bool => f false) hEqual
    exact Bool.noConfusion (show true = false from hFalse)
  refine ⟨⟨()⟩, hNot, Bool, Bool, 𝟙 Bool, ⟨()⟩, ⟨?_⟩⟩
  exact Arrow.isoMk (Iso.refl Bool) flip (by rfl)
