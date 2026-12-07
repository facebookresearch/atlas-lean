/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Tricategory.Basic

/-! Congruence of complete whiskering compositors in their two-cell arguments. -/

@[expose] public section

namespace CategoryTheory

open Category Bicategory TricategoryStruct

universe x w v u

namespace TricategoryStruct

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

/-- Equality of both two-cell arguments preserves the entire right compositor. -/
theorem whiskerRightComp_HEq {a b c : B} {f g h : a ⟶ b}
    {p p' : f ⟶ g} {q q' : g ⟶ h} (hp : p = p') (hq : q = q') (i : b ⟶ c) :
    HEq (whiskerRightComp p q i) (whiskerRightComp p' q' i) := by
  cases hp
  cases hq
  rfl

/-- Equality of both two-cell arguments preserves the entire left compositor. -/
theorem whiskerLeftComp_HEq {a b c : B} (f : a ⟶ b) {g h k : b ⟶ c}
    {p p' : g ⟶ h} {q q' : h ⟶ k} (hp : p = p') (hq : q = q') :
    HEq (whiskerLeftComp f p q) (whiskerLeftComp f p' q') := by
  cases hp
  cases hq
  rfl

/-- Equality of all three two-cell arguments preserves the whole right compositor. -/
theorem whiskerRightComp₃_HEq {a b c : B} {f g h k : a ⟶ b}
    {p p' : f ⟶ g} {q q' : g ⟶ h} {r r' : h ⟶ k}
    (hp : p = p') (hq : q = q') (hr : r = r') (i : b ⟶ c) :
    HEq (TricategoryStruct.whiskerRightComp₃ p q r i)
      (TricategoryStruct.whiskerRightComp₃ p' q' r' i) := by
  cases hp
  cases hq
  cases hr
  rfl

/-- Equality of all three two-cell arguments preserves the whole left compositor. -/
theorem whiskerLeftComp₃_HEq {a b c : B} (f : a ⟶ b) {g h k l : b ⟶ c}
    {p p' : g ⟶ h} {q q' : h ⟶ k} {r r' : k ⟶ l}
    (hp : p = p') (hq : q = q') (hr : r = r') :
    HEq (TricategoryStruct.whiskerLeftComp₃ f p q r)
      (TricategoryStruct.whiskerLeftComp₃ f p' q' r') := by
  cases hp
  cases hq
  cases hr
  rfl

end TricategoryStruct

end CategoryTheory

#print axioms CategoryTheory.TricategoryStruct.whiskerRightComp₃_HEq
#print axioms CategoryTheory.TricategoryStruct.whiskerLeftComp₃_HEq
