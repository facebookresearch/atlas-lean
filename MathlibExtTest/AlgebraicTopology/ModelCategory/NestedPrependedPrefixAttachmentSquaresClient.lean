/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedPrefixAttachmentSquares



noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization
open TransfiniteCompositionOfShape.OriginalWithTop (old_notMax indexEquiv)

namespace HomotopicalAlgebra.CellularNestedPrependedPrefixCofanMaps

open CellularOriginalClosedPrefixAttachments (prefixAttachment prefixAttachment_sameCofans)
open CellularNestedRawFrontComparison (a smallFront largeFront)
open CellularNestedCompletedFrontDiagrams (completedStageIndex completedStageLabel)
open EffectiveCellularSubcomplexContainment (SupportLE)
open AttachCells.OriginalCofanComparison

universe u v w

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)
  {JS JL : Type w} [LinearOrder JS] [OrderBot JS] [SuccOrder JS] [WellFoundedLT JS]
  [LinearOrder JL] [OrderBot JL] [SuccOrder JL] [WellFoundedLT JL]
  (KS : JS → OriginalInnerShape.{w}) (KL : JL → OriginalInnerShape.{w})
  {ZS ZL : C} {eS : pushout (a d hCell c s t hst) k ⟶ ZS} {eL : pushout s.inclusion k ⟶ ZL}
  (suffixS : TransfiniteCompositionOfShape JS eS) (suffixL : TransfiniteCompositionOfShape JL eL)
  (tailS : ∀ j : JS, RelativeCellComplex.{w} (fun _ : (KS j).carrier => d.I.homFamily)
    (suffixS.F.map (homOfLE (Order.le_succ j))))
  (tailL : ∀ j : JL, RelativeCellComplex.{w} (fun _ : (KL j).carrier => d.I.homFamily)
    (suffixL.F.map (homOfLE (Order.le_succ j))))
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)
  (j : O) (hj : ¬ IsMax j)

local notation "smallRaw" => smallFront d hCell c s t hst k
local notation "largeRaw" => largeFront d hCell c s k
local notation "PS" => prefixAttachment d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget (j : WithTop O) (old_notMax j)
local notation "PL" => prefixAttachment d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget (j : WithTop O) (old_notMax j)
local notation "dataS" => prefixAttachment_sameCofans d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget (j : WithTop O) (old_notMax j)
local notation "dataL" => prefixAttachment_sameCofans d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget (j : WithTop O) (old_notMax j)
local notation "decodeS" => CellularOriginalClosedPrefixAttachments.SameCofans.indexEquiv dataS
local notation "decodeL" => CellularOriginalClosedPrefixAttachments.SameCofans.indexEquiv dataL
open CellularNestedPrependedPrefixSuccessorSquares (prefixStageSquare prefixStageSquare_source)
open CellularNestedPrependedPrefixDiagrams (reindexedCompare)

local notation "sq" => prefixStageSquare d hCell c s t hst k emptySource emptyTarget hSource hTarget
  KS KL suffixS suffixL tailS tailL (j : WithTop O) (old_notMax j)
local notation "δ" => reindexedCompare d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget
local notation "μ₁" => sourceComparison d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj
local notation "μ₂" => targetComparison d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj
local notation "selected" => prefixIndex d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj
local notation "selectedLabel" => prefixIndex_label d hCell c s t hst k KS KL
  suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget j hj

/-- Both chosen attaching legs commute with the original maps of the two named prefixes. -/
public theorem original_nested_prefix_attaching_legs :
    ((PS).g₁ ≫ (δ).app (j : WithTop O) = μ₁ ≫ (PL).g₁) ∧
      ((PS).g₂ ≫ (sq).right = μ₂ ≫ (PL).g₂) := by
  have source := prefixSourceAttachment_square d hCell c s t hst k KS KL
    suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget j hj
  have stage := prefixStageSquare_source d hCell c s t hst k
    emptySource emptyTarget hSource hTarget KS KL suffixS suffixL tailS tailL
    (j : WithTop O) (old_notMax j)
  exact ⟨(congrArg (fun m => (PS).g₁ ≫ m) stage.symm).trans source,
    prefixTargetAttachment_square d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget j hj⟩

example (i : (PS).ι) :
    ((PS).cofan₂.inj i ≫ (PS).g₂) ≫ (sq).right =
      eqToHom (congrArg (fun z : d.I.toSet => z.1.right) (selectedLabel i)) ≫
        (PL).cofan₂.inj (selected i) ≫ (PL).g₂ := by
  have target := (original_nested_prefix_attaching_legs d hCell c s t hst k KS KL
    suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget j hj).2
  have inj := target_inj PS PL selected selectedLabel i
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun m => (PS).cofan₂.inj i ≫ m) target).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun m => m ≫ (PL).g₂) inj).trans (Category.assoc _ _ _))))

example : (PS).m ≫ μ₂ = μ₁ ≫ (PL).m :=
  generatorComparison d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget j hj

end HomotopicalAlgebra.CellularNestedPrependedPrefixCofanMaps
