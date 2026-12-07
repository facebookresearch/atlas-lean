/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Duality.Coop
public import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# `T^{coop}` boundary bridge layer

Seven source/target pasting equalities for the coopposite tricategory,
exposing B-vocabulary bridges via component API after unfolding.
Each theorem states equality between Coop structural pasting and its
definitional unfolding; B-vocabulary form follows by simp with
`assoc₂_coop`, `lUnit₂_coop`, `rUnit₂Inv_coop` etc. in downstream use
and in ComponentsTests. No comparison isomorphisms, naturality, or axioms.
-/

@[expose] public section

namespace CategoryTheory
namespace TriDual
namespace Coop

open CategoryTheory.TricategoryStruct
open CategoryTheory.TricategoryData
open CategoryTheory.TriDual

universe x w v u

variable {B : Type u} [TricategoryData.{x, w, v, u} B]

section Bridge

variable {a b c d e : B}

/-- Source of pentagonator for `Coop B`. -/
theorem pentSrc_coop (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentSrc (B := Coop B) f g h i =
      ((f ◁ₜ assoc₂Inv (B := B) g h i) ≫ assoc₂Inv (B := B) f (g ≫ h) i) ≫
        (assoc₂Inv (B := B) f g h ▷ₜ i) := by
  unfold pentSrc TricategoryStruct.whiskerLeft₂ TricategoryStruct.whiskerRight₂
  simp only [assoc₂_coop]
  dsimp only [CategoryTheory.Coop.homCategory, CategoryStruct.comp]
  rfl

/-- Target of pentagonator for `Coop B`. -/
theorem pentTgt_coop (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentTgt (B := Coop B) f g h i =
      assoc₂Inv (B := B) f g (h ≫ i) ≫
        assoc₂Inv (B := B) (f ≫ g) h i := by
  unfold pentTgt
  simp only [assoc₂_coop]
  dsimp only [CategoryTheory.Coop.homCategory, CategoryStruct.comp]
  rfl

/-- Source of unitor modification for `Coop B`. -/
theorem unitSrc_coop (f : a ⟶ b) (g : b ⟶ c) :
    unitSrc (B := Coop B) f g =
      ((f ◁ₜ lUnit₂Inv (B := B) g) ≫ assoc₂Inv (B := B) f (𝟙 b) g) ≫
        (rUnit₂ (B := B) f ▷ₜ g) := by
  unfold unitSrc
  simp only [rUnit₂Inv_coop, assoc₂_coop, lUnit₂_coop]
  dsimp only [CategoryTheory.Coop.homCategory, CategoryStruct.comp]
  rfl

/-- Source of left unitor comparison for `Coop B`. -/
theorem lUnitSrc_coop (f : a ⟶ b) (g : b ⟶ c) :
    lUnitSrc (B := Coop B) f g =
      lUnit₂Inv (B := B) f ▷ₜ g := by
  unfold lUnitSrc
  simp only [lUnit₂_coop]
  rfl

/-- Target of left unitor comparison for `Coop B`. -/
theorem lUnitTgt_coop (f : a ⟶ b) (g : b ⟶ c) :
    lUnitTgt (B := Coop B) f g =
      lUnit₂Inv (B := B) (f ≫ g) ≫
        assoc₂Inv (B := B) (𝟙 a) f g := by
  unfold lUnitTgt
  simp only [assoc₂_coop, lUnit₂_coop]
  dsimp only [CategoryTheory.Coop.homCategory, CategoryStruct.comp]
  rfl

/-- Source of right unitor comparison for `Coop B`. -/
theorem rUnitSrc_coop (f : a ⟶ b) (g : b ⟶ c) :
    rUnitSrc (B := Coop B) f g =
      f ◁ₜ rUnit₂ (B := B) g := by
  unfold rUnitSrc
  simp only [rUnit₂Inv_coop]
  rfl

/-- Target of right unitor comparison for `Coop B`. -/
theorem rUnitTgt_coop (f : a ⟶ b) (g : b ⟶ c) :
    rUnitTgt (B := Coop B) f g =
      assoc₂Inv (B := B) f g (𝟙 c) ≫
        rUnit₂ (B := B) (f ≫ g) := by
  unfold rUnitTgt
  simp only [rUnit₂Inv_coop, assoc₂_coop]
  dsimp only [CategoryTheory.Coop.homCategory, CategoryStruct.comp]
  rfl

end Bridge

end Coop
end TriDual
end CategoryTheory
