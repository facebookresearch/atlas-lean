/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.RightTransfer.OriginalRank
public import MathlibExt.AlgebraicTopology.ModelCategory.StructuredReplacementComparisons

/-!
# Complete structured replacements from actual fixed source eligibility

Both fixed-rank free-source dictionaries and the acyclic-cell proof construct
the target model and its generation. The complete original source factories
then construct the underlying Q/R comparisons and the derived forgetful
functor. No target model, replacement outcome or comparison is supplied.
The source and target cardinals and bottoms may be independent. Fixed source
eligibility is never promoted to uniform relative smallness.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe wC wD uC vC uD vD

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.OriginalSourceReplacementComparisons

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D]
  {κC : Cardinal.{wC}} [Fact κC.IsRegular] [OrderBot κC.ord.ToType]
  (d : CofibrantGenerationData C κC)
  (L : C ⥤ D) (U : D ⥤ C) (κD : Cardinal.{wD})
  [Fact κD.IsRegular] [OrderBot κD.ord.ToType]
  [HasLimitsOfSize.{wD, wD} D] [HasColimitsOfSize.{wD, wD} D]
  [(d.I.strictMap L).IsCardinalForSmallObjectArgument κD]
  [(d.J.strictMap L).IsCardinalForSmallObjectArgument κD]
  (adj : L ⊣ U) (hAcyclic : (d.J.strictMap L).rlp.llp ≤ RightTransfer.weakClass U)

/-- The actual fixed source algorithms and acyclic-cell proof construct the full target model. -/
def transfer : RightTransfer.OriginalRankModelTransfer L U d.I d.J κD :=
  RightTransfer.originalRankModelTransfer L U d.I d.J κD adj d.I_rlp d.J_rlp hAcyclic

local notation "t" => transfer d L U κD adj hAcyclic

/-- The two genuine generations construct all structured replacement and underlying comparison
data.
-/
def comparisons :
    letI : ModelCategory D := (t).model
    StructuredReplacementComparisons.ComparisonData U := by
  letI : ModelCategory D := (t).model
  exact StructuredReplacementComparisons.construct U
    d.cofibrantFactorizationData d.fibrantFactorizationData
    (t).generation.cofibrantFactorizationData (t).generation.fibrantFactorizationData
    (t).weak_eq adj (t).fibrations_eq

local notation "c" => comparisons d L U κD adj hAcyclic

/-- The original base replacement record stays at its original source rank. -/
theorem original_base :
    letI : ModelCategory D := (t).model
    (c).base = GeneratedFunctorialReplacements.fromGeneration d := by
  let : ModelCategory D := (t).model
  rfl

/-- The entire actual target replacement record is that of the produced fixed-rank generation. -/
theorem original_target :
    letI : ModelCategory D := (t).model
    (c).structured = (t).replacements := by
  let : ModelCategory D := (t).model
  rfl

/-- The full original free banks remain literal strict images, at the unchanged target rank. -/
theorem original_banks :
    letI : ModelCategory D := (t).model
    (t).generation.I = d.I.strictMap L ∧ (t).generation.J = d.J.strictMap L := by
  let : ModelCategory D := (t).model
  exact ⟨(t).generation_I, (t).generation_J⟩

/-- All four complete original factor records survive in the comparison output. -/
theorem original_factors :
    letI : ModelCategory D := (t).model
    (c).base.cofibrantFactor = d.cofibrantFactorizationData ∧
      (c).base.fibrantFactor = d.fibrantFactorizationData ∧
      (c).structured.cofibrantFactor = (t).generation.cofibrantFactorizationData ∧
      (c).structured.fibrantFactor = (t).generation.fibrantFactorizationData := by
  let : ModelCategory D := (t).model
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every derived underlying arrow uses the same original target R-map and forgetful map. -/
theorem chosen_map {X Y : D} (f : X ⟶ Y) :
    letI : ModelCategory D := (t).model
    (c).chosen.map ((weakEquivalences D).Q.map f) =
      (weakEquivalences C).Q.map (U.map ((t).replacements.R.map f)) := by
  let : ModelCategory D := (t).model
  exact StructuredReplacementComparisons.chosenRight_map U
    (t).generation.cofibrantFactorizationData (t).generation.fibrantFactorizationData
    (t).weak_eq adj (t).fibrations_eq f

/-- The full Q comparison is natural on every original target arrow. -/
theorem q_naturality {X Y : D} (f : X ⟶ Y) :
    letI : ModelCategory D := (t).model
    (((c).structured.Q ⋙ U) ⋙ (weakEquivalences C).Q).map f ≫ (c).qComparison.hom.app Y =
      (c).qComparison.hom.app X ≫ ((U ⋙ (c).base.Q) ⋙ (weakEquivalences C).Q).map f := by
  let : ModelCategory D := (t).model
  exact (c).qComparison.hom.naturality f

/-- The full R comparison is natural on every original target arrow. -/
theorem r_naturality {X Y : D} (f : X ⟶ Y) :
    letI : ModelCategory D := (t).model
    (((c).structured.R ⋙ U) ⋙ (weakEquivalences C).Q).map f ≫ (c).rComparison.hom.app Y =
      (c).rComparison.hom.app X ≫ ((U ⋙ (c).base.R) ⋙ (weakEquivalences C).Q).map f := by
  let : ModelCategory D := (t).model
  exact (c).rComparison.hom.naturality f

end HomotopicalAlgebra.OriginalSourceReplacementComparisons
