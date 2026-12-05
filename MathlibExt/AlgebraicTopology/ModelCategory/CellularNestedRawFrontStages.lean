/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedRawFrontComparison
public import MathlibExt.AlgebraicTopology.ModelCategory.CompletedComparisonStageMap

/-!
# Comparing the actual stages of two nested raw fronts

The original containment comparison is completed along the same cocone on
the smaller seed. The resulting stage comparison respects the original two
completed endpoint cocones and the bottom charts over their common source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace HomotopicalAlgebra.CellularNestedRawFrontStages

open CellularNestedRawFrontComparison (T smallFront largeFront a)
open RawCellularSubcomplexFrontComplex (completionCocone bottom_inv)
open EffectiveCellularSubcomplexContainment (SupportLE)

universe u v w

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)

/-- The small front's original comparison followed by the larger seed comparison
is the original comparison of the small seed to the ambient diagram. -/
theorem underlyingComparison : (T d hCell c s t hst).comparison ≫ t.comparison =
    s.comparison :=
  EffectiveCellularSubcomplexContainment.comparison_ambient
    d c s t hCell.effectiveCofibrations hst

/-- Compare the two actual chosen fronts on their original common order. -/
def comparisonNat : (smallFront d hCell c s t hst k).F ⟶ (largeFront d hCell c s k).F :=
  CompletedComparisonDiagram.stageComparisonNat
    (T d hCell c s t hst).comparison s.comparison t.comparison
    (underlyingComparison d hCell c s t hst) (completionCocone d c s k)

/-- On the ambient-side stage objects, the comparison is the original seed comparison. -/
theorem comparisonNat_inl (j : O) :
    pushout.inl ((T d hCell c s t hst).comparison.app j) ((completionCocone d c s k).ι.app j) ≫
      (comparisonNat d hCell c s t hst k).app j =
    t.comparison.app j ≫ pushout.inl (s.comparison.app j) ((completionCocone d c s k).ι.app j) :=
  CompletedComparisonDiagram.stageComparison_inl _ _ _ (underlyingComparison d hCell c s t hst)
    _ j

/-- On the completion-side stage objects, the comparison keeps the original fixed leg. -/
theorem comparisonNat_inr (j : O) :
    pushout.inr ((T d hCell c s t hst).comparison.app j) ((completionCocone d c s k).ι.app j) ≫
      (comparisonNat d hCell c s t hst k).app j =
    pushout.inr (s.comparison.app j) ((completionCocone d c s k).ι.app j) :=
  CompletedComparisonDiagram.stageComparison_inr _ _ _ (underlyingComparison d hCell c s t hst)
    _ j

/-- The stage comparison agrees with the original bottom charts on the shared completion. -/
theorem comparisonNat_bot :
    (smallFront d hCell c s t hst k).isoBot.inv ≫ (comparisonNat d hCell c s t hst k).app ⊥ =
      (largeFront d hCell c s k).isoBot.inv :=
  comparisonNat_inr d hCell c s t hst k ⊥

/-- The common completion leg reproduces the original completion-side whole pushout injection. -/
theorem endpoint_inr (j : O) :
    pushout.inr (s.comparison.app j) ((completionCocone d c s k).ι.app j) ≫
      (largeFront d hCell c s k).incl.app j = pushout.inr s.inclusion k := by
  let U := RawCellularSubcomplexFrontComplex.globalCocone d c s k
  let e := RawCellularSubcomplexFrontComplex.targetIso d c s k
  have h : pushout.inr (s.comparison.app j) ((completionCocone d c s k).ι.app j) ≫
      U.ι.app j = pushout.inr (RawCellularSubcomplexFrontComplex.inducedComparison d c s)
        (RawCellularSubcomplexFrontComplex.inducedCompletion d c s k) := pushout.inr_desc _ _ _
  change pushout.inr (s.comparison.app j) ((completionCocone d c s k).ι.app j) ≫
    (U.ι.app j ≫ e.hom) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun q => q ≫ e.hom) h).trans (RawCellularSubcomplexFrontComplex.target_inr d c s k))

/-- The stage comparison retains the same entire endpoint map supplied by the nested pushout. -/
theorem comparisonNat_endpoint (j : O) :
    (smallFront d hCell c s t hst k).incl.app j ≫
      CellularNestedRawFrontComparison.comparison d hCell c s t hst k =
    (comparisonNat d hCell c s t hst k).app j ≫ (largeFront d hCell c s k).incl.app j := by
  let hs := (smallFront d hCell c s t hst k).incl.app j
  let ht := (largeFront d hCell c s k).incl.app j
  let q := CellularNestedRawFrontComparison.comparison d hCell c s t hst k
  let g := (comparisonNat d hCell c s t hst k).app j
  change hs ≫ q = g ≫ ht
  apply pushout.hom_ext
  · have hsLeg : pushout.inl ((T d hCell c s t hst).comparison.app j)
        ((completionCocone d c s k).ι.app j) ≫ hs = t.complex.incl.app j ≫
          pushout.inl (a d hCell c s t hst) k :=
      RawCellularSubcomplexFrontComplex.endpoint_inl d t.complex (T d hCell c s t hst) k j
    have htLeg : pushout.inl (s.comparison.app j) ((completionCocone d c s k).ι.app j) ≫
        ht = c.incl.app j ≫ pushout.inl s.inclusion k :=
      RawCellularSubcomplexFrontComplex.endpoint_inl d c s k j
    have leftLeg := congrArg (fun m => m ≫ q) hsLeg
    have oldEndpoint := congrArg (fun m => t.complex.incl.app j ≫ m)
      (CellularNestedRawFrontComparison.comparison_inl d hCell c s t hst k)
    have seedEndpoint := congrArg (fun m => m ≫ pushout.inl s.inclusion k)
      (t.comparison_endpoint j)
    have ambientEndpoint := congrArg (fun m => t.comparison.app j ≫ m) htLeg.symm
    have stageLeg := congrArg (fun m => m ≫ ht) (comparisonNat_inl d hCell c s t hst k j).symm
    exact (Category.assoc _ _ _).symm.trans (leftLeg.trans
      ((Category.assoc _ _ _).trans (oldEndpoint.trans
      ((Category.assoc _ _ _).symm.trans (seedEndpoint.trans
      ((Category.assoc _ _ _).trans (ambientEndpoint.trans
      ((Category.assoc _ _ _).symm.trans (stageLeg.trans (Category.assoc _ _ _))))))))))
  · have hsLeg : pushout.inr ((T d hCell c s t hst).comparison.app j)
        ((completionCocone d c s k).ι.app j) ≫ hs =
          pushout.inr (a d hCell c s t hst) k :=
      endpoint_inr d hCell t.complex (T d hCell c s t hst) k j
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ q) hsLeg).trans
      ((CellularNestedRawFrontComparison.comparison_inr d hCell c s t hst k).trans
        ((endpoint_inr d hCell c s k j).symm.trans
        ((congrArg (fun m => m ≫ ht) (comparisonNat_inr d hCell c s t hst k j).symm).trans
          (Category.assoc _ _ _)))))

end HomotopicalAlgebra.CellularNestedRawFrontStages
