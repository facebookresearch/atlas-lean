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
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.Components

/-!
# `T^{coop}` boundary bridge tests

Seven regression tests pinning Coop boundary bridges via component API.
Each test uses arbitrary `TricategoryData` B and verifies that after unfolding
`pentSrc` etc. and simplifying with `assoc₂_coop`, `lUnit₂_coop`,
`rUnit₂Inv_coop`, the resulting B-vocabulary form matches expected inverse
associator and swapped unitor choices. No comparison isomorphisms or axioms.
-/

namespace CategoryTheory.TriDual.Coop.ComponentsTests

open CategoryTheory CategoryTheory.TricategoryStruct CategoryTheory.TricategoryData
open CategoryTheory.TriDual CategoryTheory.TriDual.Coop

universe x w v u

variable {B : Type u} [TricategoryData.{x, w, v, u} B]

/-- pentSrc_coop pins inverse associator order. -/
example {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentSrc (B := Coop B) f g h i =
      ((f ◁ₜ assoc₂Inv (B := B) g h i) ≫ assoc₂Inv (B := B) f (g ≫ h) i) ≫
        (assoc₂Inv (B := B) f g h ▷ₜ i) :=
  pentSrc_coop f g h i

/-- pentTgt_coop pins inverse associator. -/
example {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    pentTgt (B := Coop B) f g h i =
      assoc₂Inv (B := B) f g (h ≫ i) ≫
        assoc₂Inv (B := B) (f ≫ g) h i :=
  pentTgt_coop f g h i

/-- unitSrc_coop pins rUnit₂, assoc₂Inv, lUnit₂Inv in B. -/
example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    unitSrc (B := Coop B) f g =
      ((f ◁ₜ lUnit₂Inv (B := B) g) ≫ assoc₂Inv (B := B) f (𝟙 b) g) ≫
        (rUnit₂ (B := B) f ▷ₜ g) :=
  unitSrc_coop f g

/-- lUnitSrc_coop pins whiskerRight of lUnit₂Inv in B. -/
example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    lUnitSrc (B := Coop B) f g =
      lUnit₂Inv (B := B) f ▷ₜ g :=
  lUnitSrc_coop f g

/-- lUnitTgt_coop pins assoc₂Inv then lUnit₂Inv in B. -/
example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    lUnitTgt (B := Coop B) f g =
      lUnit₂Inv (B := B) (f ≫ g) ≫
        assoc₂Inv (B := B) (𝟙 a) f g :=
  lUnitTgt_coop f g

/-- rUnitSrc_coop pins whiskerLeft of rUnit₂ in B. -/
example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    rUnitSrc (B := Coop B) f g =
      f ◁ₜ rUnit₂ (B := B) g :=
  rUnitSrc_coop f g

/-- rUnitTgt_coop pins rUnit₂ then assoc₂Inv in B. -/
example {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    rUnitTgt (B := Coop B) f g =
      assoc₂Inv (B := B) f g (𝟙 c) ≫
        rUnit₂ (B := B) (f ≫ g) :=
  rUnitTgt_coop f g

end CategoryTheory.TriDual.Coop.ComponentsTests
