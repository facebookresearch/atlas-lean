/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalSourceReplacementComparisons
public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedAdjunctionCoherence

/-!
# Clients of structured replacements from the original fixed source data

The free-source banks at the supplied target cardinal construct the target model.
These clients keep its factors, underlying weak maps and natural comparisons,
then form the full chosen-derived adjunction from those same replacements.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe wC wD uC vC uD vD

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace HomotopicalAlgebra.OriginalStructuredReplacementClients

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

local notation "t" => OriginalSourceReplacementComparisons.transfer d L U κD adj hAcyclic
local notation "c" => OriginalSourceReplacementComparisons.comparisons d L U κD adj hAcyclic

/-- The original eligibility and acyclic-cell data construct the complete target model. -/
@[instance_reducible]
def targetModel : ModelCategory D := (t).model

/-- Both actual banks and the full original source replacement datum stay unchanged. -/
theorem retainedBanksAndSource :
    letI : ModelCategory D := (t).model
    (t).generation.I = d.I.strictMap L ∧ (t).generation.J = d.J.strictMap L ∧
      (c).base = GeneratedFunctorialReplacements.fromGeneration d  := by
  let : ModelCategory D := (t).model
  exact ⟨(t).generation_I, (t).generation_J,
    OriginalSourceReplacementComparisons.original_base d L U κD adj hAcyclic⟩

/-- Both generated weak maps remain weak after the actual forgetful functor. -/
theorem underlyingWeakMaps (X : D) :
    letI : ModelCategory D := (t).model
    weakEquivalences C (U.map ((c).structured.q.app X)) ∧
      weakEquivalences C (U.map ((c).structured.r.app X))  := by
  let : ModelCategory D := (t).model
  have hq : weakEquivalences D ((c).structured.q.app X) :=
    ((c).structured.q_trivialFibration X).2
  have hr : weakEquivalences D ((c).structured.r.app X) :=
    ((c).structured.r_trivialCofibration X).2
  rw [(t).weak_eq] at hq hr
  exact ⟨hq, hr⟩

/-- Every represented derived forgetful arrow keeps the actual generated R-map. -/
theorem retainedDerivedMap {X Y : D} (f : X ⟶ Y) :
    letI : ModelCategory D := (t).model
    (c).chosen.map ((weakEquivalences D).Q.map f) =
      (weakEquivalences C).Q.map (U.map ((t).replacements.R.map f)) :=
  OriginalSourceReplacementComparisons.chosen_map d L U κD adj hAcyclic f

/-- The constructed model and created classes supply the Quillen proof and full derived adjunction.
-/
def constructedDerivedAdjunction :
    letI : ModelCategory D := (t).model
    QuillenDerivedAdjunctionData adj := by
  letI : ModelCategory D := (t).model
  letI : adj.IsQuillenAdjunction :=
    StructuredReplacementComparisons.actualQuillen U (t).weak_eq adj (t).fibrations_eq
  exact DerivedAdjunctionCoherence.chosenDerivedAdjunctionData adj (c).base (c).structured

/-- The complete source comparison is the original chosen counit comparison. -/
theorem retainedLeftComparison :
    letI : ModelCategory D := (t).model
    letI : adj.IsQuillenAdjunction :=
      StructuredReplacementComparisons.actualQuillen U (t).weak_eq adj (t).fibrations_eq
    (constructedDerivedAdjunction d L U κD adj hAcyclic).leftComparison =
      DerivedFunctorCoherence.leftComparison adj (c).base := rfl

/-- The complete target comparison is the original chosen unit comparison. -/
theorem retainedRightComparison :
    letI : ModelCategory D := (t).model
    letI : adj.IsQuillenAdjunction :=
      StructuredReplacementComparisons.actualQuillen U (t).weak_eq adj (t).fibrations_eq
    (constructedDerivedAdjunction d L U κD adj hAcyclic).rightComparison =
      DerivedFunctorCoherence.rightComparison adj (c).structured := rfl

end HomotopicalAlgebra.OriginalStructuredReplacementClients
