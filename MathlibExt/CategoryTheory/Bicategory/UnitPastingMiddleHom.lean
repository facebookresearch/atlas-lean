/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Bicategory.UnitPastingParts

/-! The full middle unit block as the hom projection of its supplied entire Pi Iso. -/

@[expose] public section

namespace CategoryTheory.Bicategory

open Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The full middle block retains its supplied Pi hom and both complete structural frames. -/
def leftUnitMiddleHom {a0 a1 a2 a3 a4 a5 a6 : B}
    (v : a0 ⟶ a5) (w : a5 ⟶ a4) (u : a4 ⟶ a2) (q : a2 ⟶ a3)
    (r : a3 ⟶ a1) (k : a5 ⟶ a6) (l : a6 ⟶ a3)
    (theta : w ≫ u ≫ q ⟶ k ≫ l) :
    v ≫ w ≫ u ≫ q ≫ r ⟶ v ≫ k ≫ l ≫ r :=
  𝟙 _ ⊗≫ v ◁ (theta ▷ r) ⊗≫ 𝟙 _

/-- The entire Iso middle block has exactly the hom-projection recipe with all frames retained. -/
theorem leftUnitMiddle_eq_hom {a0 a1 a2 a3 a4 a5 a6 : B}
    (v : a0 ⟶ a5) (w : a5 ⟶ a4) (u : a4 ⟶ a2) (q : a2 ⟶ a3)
    (r : a3 ⟶ a1) (k : a5 ⟶ a6) (l : a6 ⟶ a3)
    (E : w ≫ u ≫ q ≅ k ≫ l) :
    leftUnitMiddle v w u q r k l E = leftUnitMiddleHom v w u q r k l E.hom := rfl

/-- All coefficients and the entire projected Pi hom preserve the complete middle block. -/
theorem leftUnitMiddleHom_HEq {a0 a1 a2 a3 a4 a5 a6 : B}
    {v v' : a0 ⟶ a5} {w w' : a5 ⟶ a4} {u u' : a4 ⟶ a2} {q q' : a2 ⟶ a3}
    {r r' : a3 ⟶ a1} {k k' : a5 ⟶ a6} {l l' : a6 ⟶ a3}
    (hv : v = v') (hw : w = w') (hu : u = u') (hq : q = q')
    (hr : r = r') (hk : k = k') (hl : l = l')
    {theta : w ≫ u ≫ q ⟶ k ≫ l} {theta' : w' ≫ u' ≫ q' ⟶ k' ≫ l'}
    (htheta : HEq theta theta') :
    HEq (leftUnitMiddleHom v w u q r k l theta)
      (leftUnitMiddleHom v' w' u' q' r' k' l' theta') := by
  cases hv
  cases hw
  cases hu
  cases hq
  cases hr
  cases hk
  cases hl
  cases htheta
  rfl

end CategoryTheory.Bicategory

#print axioms CategoryTheory.Bicategory.leftUnitMiddle_eq_hom
#print axioms CategoryTheory.Bicategory.leftUnitMiddleHom_HEq
