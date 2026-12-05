/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageFactorization
public import MathlibExtTest.AlgebraicTopology.ModelCategory.UnderFreeImageEligibilityClient

/-! Test the same chosen factorization on a nonidentity square rooted at false-pointed Bool. -/

@[expose] public section

noncomputable section

universe w

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra.UnderFreeImageCellComplex

namespace HomotopicalAlgebra.UnderFreeImageEligibility.Client

/-- The left leg fixes the root but collapses the other Boolean. -/
abbrev boolCollapse : pointedBool ⟶ pointedBool :=
  Under.homMk (↾(fun _ : Bool => false)) rfl

/-- The right leg fixes the target root but collapses all other points. -/
abbrev optionCollapse : pointedOption ⟶ pointedOption :=
  Under.homMk (↾(fun _ : Option Bool => (none : Option Bool))) rfl

/-- Both legs of the actual square are nontrivial root-preserving maps. -/
abbrev collapseSquare : Arrow.mk boolLeg ⟶ Arrow.mk boolLeg :=
  Arrow.homMk' boolCollapse optionCollapse (Under.UnderMorphism.ext rfl)

/-- The square is not the identity on the actual original arrow. -/
theorem collapseSquare_ne : collapseSquare ≠ 𝟙 (Arrow.mk boolLeg) := by
  intro he
  have h := congrArg (fun m : Arrow.mk boolLeg ⟶ Arrow.mk boolLeg => m.left.right true) he
  change false = true at h
  cases h

section SuppliedData

variable (baseModel : ModelCategory (Type))
  {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  [HasCoproducts.{w} (Under (PUnit : Type))]
  [HasIterationOfShape μ.ord.ToType (Under (PUnit : Type))]
  {d : @CofibrantGenerationData (Type) _ baseModel κ _ _}
  (h : @CellularSource (Type) _ baseModel κ _ _ d) (γ : d.I.toSet → Cardinal.{w})
  (hc : ∀ a, IsCellularCompactAt.{w} d.I a.1.left (γ a)) (hμ : ∀ a, γ a < μ)

/-- Read both chosen legs and the actual middle map at the specified concrete square. -/
theorem collapseStockMaps :
    letI := baseModel
    let P := freeFamily (PUnit : Type) d.I
    let inst : P.IsCardinalForSmallObjectArgument μ := eligibleAt_freeFamily h γ hc hμ
    let F := chosen h γ hc hμ boolLeg
    F.i = @SmallObject.ιObj _ _ P μ _ _ inst _ _ boolLeg ∧
    F.p = @SmallObject.πObj _ _ P μ _ _ inst _ _ boolLeg ∧
    chosenMap h γ hc hμ collapseSquare =
      @SmallObject.objMap _ _ P μ _ _ inst _ _ collapseSquare := by
  let := baseModel
  exact stockMaps h γ hc hμ boolLeg collapseSquare

/-- Both original square legs act on the chosen factorization, respecting all three root maps. -/
theorem collapseNaturality :
    letI := baseModel
    let F := chosen h γ hc hμ boolLeg
    let m := chosenMap h γ hc hμ collapseSquare
    ¬ Nonempty (IsInitial pointedBool) ∧ collapseSquare ≠ 𝟙 (Arrow.mk boolLeg) ∧
      F.i ≫ F.p = boolLeg ∧ F.i ≫ m = boolCollapse ≫ F.i ∧
      m ≫ F.p = F.p ≫ optionCollapse ∧
      pointedBool.hom ≫ F.i.right = F.Z.hom ∧
      F.Z.hom ≫ m.right = F.Z.hom ∧ F.Z.hom ≫ F.p.right = pointedOption.hom := by
  let := baseModel
  obtain ⟨hfac, hi, hp⟩ := chosenNaturality h γ hc hμ boolLeg collapseSquare
  exact ⟨pointedBool_noninitial, collapseSquare_ne, hfac, hi, hp, Under.w _, Under.w _, Under.w _⟩

end SuppliedData

end HomotopicalAlgebra.UnderFreeImageEligibility.Client
