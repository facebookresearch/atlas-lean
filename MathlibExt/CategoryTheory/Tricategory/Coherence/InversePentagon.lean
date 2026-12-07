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

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.UnderlyingGraph
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Equivalence
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Mate

/-!
# A general neutral mixed inverse pentagon corner

Four arbitrary composable one-cells admit the mixed inverse corner of the
actual pentagonator. The mapped and composite adjoint equivalences retain
their chosen unit and counit data, and the resulting hom is their native mate.

Only tricategory cells are required. Periodic one-cell words are specializations
of this same general API, not additional constructions. This is a neutral
subpaste, not either full biadjoint higher identity or an unpermuted literal
paper-convention cut.
-/

@[expose] public section

namespace CategoryTheory.TricategoryCells

open Bicategory Pseudofunctor TricategoryStruct TricategoryData

universe x w v u

variable {T : Type u} [instT : TricategoryCells.{x, w, v, u} T]
variable {a b c d e : T}

/-- The mixed inverse pentagon corner for arbitrary composable one-cells
retains the native associator pseudo-inverses and actual pentagonator. -/
noncomputable def inversePentagonCornerIso
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    (((TricategoryData.assocEquiv f (g ≫ h) i).inv ≫
        ((TricategoryData.assocEquiv f g h).inv ▷ₜ i)) ≫
      TricategoryData.assoc₂ (f ≫ g) h i) ≅
    (f ◁ₜ TricategoryData.assoc₂ g h i) ≫
      (TricategoryData.assocEquiv f g (h ≫ i)).inv := by
  let P : a ⟶ c := f ≫ g
  let R : (a ⟶ d) ⥤ᵖ (a ⟶ e) := TricategoryStruct.postComp a i
  let E1 : ((P ≫ h) ≫ i) ≌ ((f ≫ (g ≫ h)) ≫ i) :=
    R.mapEquivalenceViaAdjunction (TricategoryData.assocEquiv f g h)
  let E2 : ((f ≫ (g ≫ h)) ≫ i) ≌ (f ≫ ((g ≫ h) ≫ i)) :=
    TricategoryData.assocEquiv f (g ≫ h) i
  let E12 : ((P ≫ h) ≫ i) ≌ (f ≫ ((g ≫ h) ≫ i)) :=
    E1.transViaAdjunction E2
  let E5 : (P ≫ (h ≫ i)) ≌ (f ≫ (g ≫ (h ≫ i))) :=
    TricategoryData.assocEquiv f g (h ≫ i)
  let a1 : ((P ≫ h) ≫ i) ⟶ ((f ≫ (g ≫ h)) ≫ i) :=
    TricategoryData.assoc₂ f g h ▷ₜ i
  let a2 : ((f ≫ (g ≫ h)) ≫ i) ⟶ (f ≫ ((g ≫ h) ≫ i)) :=
    TricategoryData.assoc₂ f (g ≫ h) i
  let a3 : (f ≫ ((g ≫ h) ≫ i)) ⟶ (f ≫ (g ≫ (h ≫ i))) :=
    f ◁ₜ TricategoryData.assoc₂ g h i
  let a4 : ((P ≫ h) ≫ i) ⟶ (P ≫ (h ≫ i)) :=
    TricategoryData.assoc₂ P h i
  let theta : E12.hom ≫ a3 ≅ a4 ≫ E5.hom :=
    Bicategory.associator (B := a ⟶ e) a1 a2 a3 ≪≫
      TricategoryCells.pentagonator f g h i
  let inverseSquare : a3 ≫ E5.inv ≅ E12.inv ≫ a4 :=
    Bicategory.SpecifiedEquivalence.inverseNaturalityIso
      E12.toSpecified E5.toSpecified a4 a3 theta.symm
  change E12.inv ≫ a4 ≅ a3 ≫ E5.inv
  exact inverseSquare.symm

/-- The general corner's hom is the native mate for its actual mapped and
composite adjunction choices. -/
theorem inversePentagonCornerIso_hom_eq_mate
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    let P : a ⟶ c := f ≫ g
    let R : (a ⟶ d) ⥤ᵖ (a ⟶ e) := TricategoryStruct.postComp a i
    let E1 : ((P ≫ h) ≫ i) ≌ ((f ≫ (g ≫ h)) ≫ i) :=
      R.mapEquivalenceViaAdjunction (TricategoryData.assocEquiv f g h)
    let E2 : ((f ≫ (g ≫ h)) ≫ i) ≌ (f ≫ ((g ≫ h) ≫ i)) :=
      TricategoryData.assocEquiv f (g ≫ h) i
    let E12 : ((P ≫ h) ≫ i) ≌ (f ≫ ((g ≫ h) ≫ i)) :=
      E1.transViaAdjunction E2
    let E5 : (P ≫ (h ≫ i)) ≌ (f ≫ (g ≫ (h ≫ i))) :=
      TricategoryData.assocEquiv f g (h ≫ i)
    let a1 : ((P ≫ h) ≫ i) ⟶ ((f ≫ (g ≫ h)) ≫ i) :=
      TricategoryData.assoc₂ f g h ▷ₜ i
    let a2 : ((f ≫ (g ≫ h)) ≫ i) ⟶ (f ≫ ((g ≫ h) ≫ i)) :=
      TricategoryData.assoc₂ f (g ≫ h) i
    let a3 : (f ≫ ((g ≫ h) ≫ i)) ⟶ (f ≫ (g ≫ (h ≫ i))) :=
      f ◁ₜ TricategoryData.assoc₂ g h i
    let a4 : ((P ≫ h) ≫ i) ⟶ (P ≫ (h ≫ i)) :=
      TricategoryData.assoc₂ P h i
    let theta : E12.hom ≫ a3 ≅ a4 ≫ E5.hom :=
      Bicategory.associator (B := a ⟶ e) a1 a2 a3 ≪≫
        TricategoryCells.pentagonator f g h i
    (inversePentagonCornerIso f g h i).hom =
      Bicategory.mateEquiv E12.toAdjunction E5.toAdjunction theta.inv := by
  dsimp only
  let P : a ⟶ c := f ≫ g
  let R : (a ⟶ d) ⥤ᵖ (a ⟶ e) := TricategoryStruct.postComp a i
  let E1 : ((P ≫ h) ≫ i) ≌ ((f ≫ (g ≫ h)) ≫ i) :=
    R.mapEquivalenceViaAdjunction (TricategoryData.assocEquiv f g h)
  let E2 : ((f ≫ (g ≫ h)) ≫ i) ≌ (f ≫ ((g ≫ h) ≫ i)) :=
    TricategoryData.assocEquiv f (g ≫ h) i
  let E12 : ((P ≫ h) ≫ i) ≌ (f ≫ ((g ≫ h) ≫ i)) :=
    E1.transViaAdjunction E2
  let E5 : (P ≫ (h ≫ i)) ≌ (f ≫ (g ≫ (h ≫ i))) :=
    TricategoryData.assocEquiv f g (h ≫ i)
  let a1 : ((P ≫ h) ≫ i) ⟶ ((f ≫ (g ≫ h)) ≫ i) :=
    TricategoryData.assoc₂ f g h ▷ₜ i
  let a2 : ((f ≫ (g ≫ h)) ≫ i) ⟶ (f ≫ ((g ≫ h) ≫ i)) :=
    TricategoryData.assoc₂ f (g ≫ h) i
  let a3 : (f ≫ ((g ≫ h) ≫ i)) ⟶ (f ≫ (g ≫ (h ≫ i))) :=
    f ◁ₜ TricategoryData.assoc₂ g h i
  let a4 : ((P ≫ h) ≫ i) ⟶ (P ≫ (h ≫ i)) :=
    TricategoryData.assoc₂ P h i
  let theta : E12.hom ≫ a3 ≅ a4 ≫ E5.hom :=
    Bicategory.associator (B := a ⟶ e) a1 a2 a3 ≪≫
      TricategoryCells.pentagonator f g h i
  change
    (Bicategory.SpecifiedEquivalence.inverseNaturalityIso
      E12.toSpecified E5.toSpecified a4 a3 theta.symm).inv =
        Bicategory.mateEquiv E12.toAdjunction E5.toAdjunction theta.inv
  exact Bicategory.Equivalence.inverseNaturalityIso_inv_eq_mate
    E12 E5 a4 a3 theta.symm

end CategoryTheory.TricategoryCells
