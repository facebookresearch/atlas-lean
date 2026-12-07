/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic

/-! Whole bicategorical unitor recipes retaining their original chosen adjunction data. -/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe wM vM uM

namespace Bicategory

variable {D : Type uM} [Bicategory.{wM, vM} D]

/-- The two-sided mate of the given triangle uses both actual adjunction units. -/
def unitTriangleMateIso {p q r : D} (ER : Equivalence p r) (EL : Equivalence q r)
    (A : p ⟶ q) (μ : ER.inv ≫ (A ≫ EL.hom) ≅ 𝟙 r) : A ≅ ER.hom ≫ EL.inv :=
  let γ : A ≫ EL.hom ≅ ER.hom ≫ 𝟙 r :=
    (λ_ (A ≫ EL.hom)).symm ≪≫ whiskerRightIso ER.unit (A ≫ EL.hom) ≪≫
      α_ ER.hom ER.inv (A ≫ EL.hom) ≪≫ whiskerLeftIso ER.hom μ
  let χ : A ≅ (ER.hom ≫ 𝟙 r) ≫ EL.inv :=
    (ρ_ A).symm ≪≫ whiskerLeftIso A EL.unit ≪≫
      (α_ A EL.hom EL.inv).symm ≪≫ whiskerRightIso γ EL.inv
  χ ≪≫ whiskerRightIso (ρ_ ER.hom) EL.inv

/-- The actual mate is the native pair of adjunction hom equivalences, with its unitor frame. -/
theorem unitTriangleMateIso_hom {p q r : D} (ER : Equivalence p r)
    (EL : Equivalence q r) (A : p ⟶ q) (μ : ER.inv ≫ (A ≫ EL.hom) ≅ 𝟙 r) :
    (unitTriangleMateIso ER EL A μ).hom =
      EL.toAdjunction.homEquiv₂ (ER.toAdjunction.homEquiv₁.symm μ.hom) ≫
        (ρ_ ER.hom).hom ▷ EL.inv := by
  simp only [unitTriangleMateIso, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom,
    Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply]
  rfl

/-- The entire source-ordered unitor recipe with its actual chosen adjunction and coherence data. -/
def unitorsRecipeIso {I J K L : D} (EL : Equivalence J I) (ER : Equivalence J I)
    (ERJ : Equivalence K J) (u r : K ⟶ J) (l : J ⟶ L) (A : K ⟶ L) (lJ : L ⟶ J)
    (nR : u ≫ ER.hom ≅ ERJ.hom ≫ EL.hom) (lambdaCell : u ≅ A ≫ lJ)
    (muCell : A ≅ r ≫ l) (nL : l ≫ lJ ≅ EL.hom ≫ EL.inv)
    (nRInv : ER.hom ≫ ER.inv ≅ ERJ.inv ≫ r) : EL.hom ≅ ER.hom :=
  let epsilonL : l ≫ (lJ ≫ ER.hom) ≅ ER.hom :=
    (α_ l lJ ER.hom).symm ≪≫ whiskerRightIso nL ER.hom ≪≫
      whiskerRightIso EL.unit.symm ER.hom ≪≫ λ_ ER.hom
  let epsilonR : ERJ.inv ≫ (r ≫ ER.hom) ≅ ER.hom :=
    (α_ ERJ.inv r ER.hom).symm ≪≫ whiskerRightIso nRInv.symm ER.hom ≪≫
      α_ ER.hom ER.inv ER.hom ≪≫ whiskerLeftIso ER.hom ER.counit ≪≫ ρ_ ER.hom
  (λ_ EL.hom).symm ≪≫ whiskerRightIso ERJ.counit.symm EL.hom ≪≫
    α_ ERJ.inv ERJ.hom EL.hom ≪≫ whiskerLeftIso ERJ.inv nR.symm ≪≫
    whiskerLeftIso ERJ.inv (whiskerRightIso lambdaCell ER.hom) ≪≫
    whiskerLeftIso ERJ.inv (α_ A lJ ER.hom) ≪≫
    whiskerLeftIso ERJ.inv (whiskerRightIso muCell (lJ ≫ ER.hom)) ≪≫
    whiskerLeftIso ERJ.inv (α_ r l (lJ ≫ ER.hom)) ≪≫
    whiskerLeftIso ERJ.inv (whiskerLeftIso r epsilonL) ≪≫ epsilonR

end Bicategory

end CategoryTheory
