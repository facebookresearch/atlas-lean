/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageJClasses
public import MathlibExtTest.AlgebraicTopology.ModelCategory.UnderFreeImageFactorizationClient

/-! Read both original base classes and the stock maps on the noninitial Bool-root square. -/

@[expose] public section

noncomputable section

universe w

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra.UnderFreeImageCellComplex
open HomotopicalAlgebra.CellularLocalizationSmallness

namespace HomotopicalAlgebra.UnderFreeImageEligibility.Client

variable (baseModel : ModelCategory (Type))
  {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  [HasCoproducts.{w} (Under (PUnit : Type))]
  [HasIterationOfShape μ.ord.ToType (Under (PUnit : Type))]
  {d : @CofibrantGenerationData (Type) _ baseModel κ _ _}
  (h : @CellularSource (Type) _ baseModel κ _ _ d) (hμ : commonSmallBound h < μ)

/-- Both class witnesses, both legs, and the middle map refer to the very same stock record. -/
theorem collapseJBaseClasses :
    letI := baseModel
    let P := freeFamily (PUnit : Type) d.J
    let inst : P.IsCardinalForSmallObjectArgument μ := eligibleAt_freeJ h μ hμ
    let F := chosenJ h hμ boolLeg
    let m := chosenMapJ h hμ collapseSquare
    ¬ Nonempty (IsInitial pointedBool) ∧ collapseSquare ≠ 𝟙 (Arrow.mk boolLeg) ∧
      F.i = @SmallObject.ιObj _ _ P μ _ _ inst _ _ boolLeg ∧
      F.p = @SmallObject.πObj _ _ P μ _ _ inst _ _ boolLeg ∧
      m = @SmallObject.objMap _ _ P μ _ _ inst _ _ collapseSquare ∧
      trivialCofibrations (Type) F.i.right ∧ fibrations (Type) F.p.right ∧
      F.i ≫ F.p = boolLeg ∧ F.i ≫ m = boolCollapse ≫ F.i ∧ m ≫ F.p = F.p ≫ optionCollapse ∧
      pointedBool.hom ≫ F.i.right = F.Z.hom ∧ F.Z.hom ≫ m.right = F.Z.hom ∧
      F.Z.hom ≫ F.p.right = pointedOption.hom := by
  let := baseModel
  obtain ⟨hi, hp, hm⟩ := stockMapsJ h hμ boolLeg collapseSquare
  obtain ⟨hleft, hright, hf, hs, ht⟩ := chosenJ_classesAndNaturality h hμ boolLeg collapseSquare
  exact ⟨pointedBool_noninitial, collapseSquare_ne, hi, hp, hm, hleft, hright, hf, hs, ht,
    Under.w _, Under.w _, Under.w _⟩

end HomotopicalAlgebra.UnderFreeImageEligibility.Client
