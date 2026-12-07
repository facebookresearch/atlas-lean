/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.TwoIsoPastings
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityTransport.Isos
import MathlibExt.CategoryTheory.Tricategory.Gray

/-! # Both composition pastings of the actual inverse Gray tensorator -/

noncomputable section

namespace CategoryTheory.Gurski.CubicalTritransformation

open Category Bicategory
open scoped GrayCategoryStruct

universe xT wT vT uT

variable {T : Type uT} [GrayCategory.{xT, wT, vT} T]

attribute [local instance] GrayCategoryStruct.homBicategory GrayCategoryStruct.homStrict

/-- The first original tensorator in the inverse composition paste in its first variable. -/
def grayTensoratorInvLeftFirstSlot {a b c : T} {f f' f'' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (η' : f' ⟶ f'') (θ : g ⟶ g') :=
  whiskerRightIso (GrayCategory.tensorator η θ).symm (η' ▷ₖ g')

/-- The second original tensorator keeps the actual first right-whiskered component. -/
def grayTensoratorInvLeftSecondSlot {a b c : T} {f f' f'' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (η' : f' ⟶ f'') (θ : g ⟶ g') :=
  whiskerLeftIso (η ▷ₖ g) (GrayCategory.tensorator η' θ).symm

/-- The full inverse first-variable clause retains both arbitrary tensorators. -/
theorem grayTensoratorInvLeftPasting {a b c : T} {f f' f'' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (η' : f' ⟶ f'') (θ : g ⟶ g') :
    IsTransportedIsoPasting (GrayCategory.tensorator (η ≫ η') θ).symm
      (grayTensoratorInvLeftFirstSlot η η' θ) (grayTensoratorInvLeftSecondSlot η η' θ) := by
  let pre := whiskerLeftIso (f ◁ₖ θ) (eqToIso (GrayCategoryOps.whiskerR_comp₂ η η' g')) ≪≫
    (α_ (f ◁ₖ θ) (η ▷ₖ g') (η' ▷ₖ g')).symm
  let middle := α_ (η ▷ₖ g) (f' ◁ₖ θ) (η' ▷ₖ g')
  let post := (α_ (η ▷ₖ g) (η' ▷ₖ g) (f'' ◁ₖ θ)).symm ≪≫
    whiskerRightIso (eqToIso (GrayCategoryOps.whiskerR_comp₂ η η' g)).symm (f'' ◁ₖ θ)
  let paste := pre ≪≫ grayTensoratorInvLeftFirstSlot η η' θ ≪≫ middle ≪≫
    grayTensoratorInvLeftSecondSlot η η' θ ≪≫ post
  have hPre : IsEqualityTransport pre :=
    isEqualityTransport_trans
      (isEqualityTransport_whiskerLeft _ (isEqualityTransport_eqToIso _))
      (isEqualityTransport_symm (isEqualityTransport_associator _ _ _))
  have hMiddle : IsEqualityTransport middle := isEqualityTransport_associator _ _ _
  have hPost : IsEqualityTransport post :=
    isEqualityTransport_trans
      (isEqualityTransport_symm (isEqualityTransport_associator _ _ _))
      (isEqualityTransport_whiskerRight (isEqualityTransport_symm
        (isEqualityTransport_eqToIso _)) _)
  have hE : GrayCategory.tensorator (η ≫ η') θ = paste.symm := by
    apply Iso.ext
    change (GrayCategory.tensorator (η ≫ η') θ).hom = paste.inv
    rw [GrayCategory.tensorator_comp_left]
    dsimp only [paste, pre, middle, post, grayTensoratorInvLeftFirstSlot,
      grayTensoratorInvLeftSecondSlot, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans, Iso.symm, Iso.refl, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
    simp only [Bicategory.Strict.associator_eqToIso,
      eqToIso.hom, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight,
      Bicategory.id_whiskerRight,
      Category.assoc, eqToHom_trans, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, eqToHom_trans]
  apply isTransportedIsoPasting_of_corridors _ _ _ pre middle post hPre hMiddle hPost
  have hDouble : paste.symm.symm = paste := by
    apply Iso.ext
    rfl
  exact (congrArg Iso.symm hE).trans hDouble

/-- The last second-variable tensorator is traversed first in the inverse paste. -/
def grayTensoratorInvRightFirstSlot {a b c : T} {f f' : a ⟶ b} {g g' g'' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') (θ' : g' ⟶ g'') :=
  whiskerLeftIso (f ◁ₖ θ) (GrayCategory.tensorator η θ').symm

/-- The first second-variable tensorator retains the actual final left-whiskered component. -/
def grayTensoratorInvRightSecondSlot {a b c : T} {f f' : a ⟶ b} {g g' g'' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') (θ' : g' ⟶ g'') :=
  whiskerRightIso (GrayCategory.tensorator η θ).symm (f' ◁ₖ θ')

/-- The complete inverse second-variable clause retains both arbitrary tensorators. -/
theorem grayTensoratorInvRightPasting {a b c : T} {f f' : a ⟶ b} {g g' g'' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    IsTransportedIsoPasting (GrayCategory.tensorator η (θ ≫ θ')).symm
      (grayTensoratorInvRightFirstSlot η θ θ') (grayTensoratorInvRightSecondSlot η θ θ') := by
  let pre := whiskerRightIso (eqToIso (GrayCategoryOps.whiskerL_comp₂ f θ θ')) (η ▷ₖ g'') ≪≫
    α_ (f ◁ₖ θ) (f ◁ₖ θ') (η ▷ₖ g'')
  let middle := (α_ (f ◁ₖ θ) (η ▷ₖ g') (f' ◁ₖ θ')).symm
  let post := α_ (η ▷ₖ g) (f' ◁ₖ θ) (f' ◁ₖ θ') ≪≫
    whiskerLeftIso (η ▷ₖ g) (eqToIso (GrayCategoryOps.whiskerL_comp₂ f' θ θ')).symm
  let paste := pre ≪≫ grayTensoratorInvRightFirstSlot η θ θ' ≪≫ middle ≪≫
    grayTensoratorInvRightSecondSlot η θ θ' ≪≫ post
  have hPre : IsEqualityTransport pre :=
    isEqualityTransport_trans
      (isEqualityTransport_whiskerRight (isEqualityTransport_eqToIso _) _)
      (isEqualityTransport_associator _ _ _)
  have hMiddle : IsEqualityTransport middle :=
    isEqualityTransport_symm (isEqualityTransport_associator _ _ _)
  have hPost : IsEqualityTransport post :=
    isEqualityTransport_trans (isEqualityTransport_associator _ _ _)
      (isEqualityTransport_whiskerLeft _ (isEqualityTransport_symm
        (isEqualityTransport_eqToIso _)))
  have hE : GrayCategory.tensorator η (θ ≫ θ') = paste.symm := by
    apply Iso.ext
    change (GrayCategory.tensorator η (θ ≫ θ')).hom = paste.inv
    rw [GrayCategory.tensorator_comp_right]
    dsimp only [paste, pre, middle, post, grayTensoratorInvRightFirstSlot,
      grayTensoratorInvRightSecondSlot, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans, Iso.symm, Iso.refl, Bicategory.whiskerLeftIso, Bicategory.whiskerRightIso]
    simp only [Bicategory.Strict.associator_eqToIso,
      eqToIso.hom, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight,
      Bicategory.id_whiskerRight,
      Category.assoc, eqToHom_trans, Category.id_comp, Category.comp_id]
    rw [← Category.assoc, eqToHom_trans]
  apply isTransportedIsoPasting_of_corridors _ _ _ pre middle post hPre hMiddle hPost
  have hDouble : paste.symm.symm = paste := by
    apply Iso.ext
    rfl
  exact (congrArg Iso.symm hE).trans hDouble

end CategoryTheory.Gurski.CubicalTritransformation
