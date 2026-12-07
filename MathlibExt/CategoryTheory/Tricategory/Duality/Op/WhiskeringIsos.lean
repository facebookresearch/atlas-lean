/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Tricategory.Duality.Op.MapId

/-! Both complete structural whiskering compositors reverse under Op. -/

@[expose] public section

namespace CategoryTheory.TriDual.Op

open Category Bicategory TricategoryStruct

universe x w v u

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

/-- The entire Op left-whiskering compositor is the original right-whiskering compositor. -/
theorem whiskerLeftComp_op {a b c : Op B} (f : a ⟶ b)
    {g h k : b ⟶ c} (u : g ⟶ h) (v : h ⟶ k) :
    whiskerLeftComp (B := Op B) f u v = whiskerRightComp (B := B) u v f := by
  with_unfolding_all
    have hSwap := TricategoryStruct.map₂Iso_op (T := B)
      (a := unop c) (b := unop b) (c := unop a)
      (Iso.refl (u ≫ v)) (λ_ (𝟙 f)).symm
    dsimp only [whiskerLeftComp, whiskerRightComp]
    erw [hSwap, mapComp_op]
    rfl

/-- The complete Op right-whiskering compositor is the original left-whiskering compositor. -/
theorem whiskerRightComp_op {a b c : Op B} {f g k : a ⟶ b}
    (u : f ⟶ g) (v : g ⟶ k) (h : b ⟶ c) :
    whiskerRightComp (B := Op B) u v h = whiskerLeftComp (B := B) h u v := by
  with_unfolding_all
    have hSwap := TricategoryStruct.map₂Iso_op (T := B)
      (a := unop c) (b := unop b) (c := unop a)
      (λ_ (𝟙 h)).symm (Iso.refl (u ≫ v))
    dsimp only [whiskerLeftComp, whiskerRightComp]
    erw [hSwap, mapComp_op]
    rfl

end CategoryTheory.TriDual.Op

#print axioms CategoryTheory.TriDual.Op.whiskerLeftComp_op
#print axioms CategoryTheory.TriDual.Op.whiskerRightComp_op
