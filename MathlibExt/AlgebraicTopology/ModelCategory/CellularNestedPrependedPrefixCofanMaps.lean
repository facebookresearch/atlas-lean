/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedCompletedFrontSteps
public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalClosedPrefixCofanReadback
public import MathlibExt.AlgebraicTopology.RelativeCellComplex.OriginalAttachingCofanComparison

/-!
# Cofans of two named nested closed prefixes

At a nonmaximal old vertex, the index map decodes the smaller prefix
attachment, uses the original completed front's dependent embedding, and
encodes into the larger prefix attachment. Both chosen cofan maps use that
one index map, and commute with the original coproduct of generators.
-/

@[expose] public section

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
local notation "σ" => completedStageIndex d hCell c s t hst k
  emptySource emptyTarget hSource hTarget j hj

/-- Compare the actual dependent indices of the two flattened prefix attachments. -/
def prefixIndex : (PS).ι ↪ (PL).ι :=
  ((decodeS).toEmbedding.trans σ).trans (decodeL).symm.toEmbedding

local notation "index" => prefixIndex d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj

/-- Decoding the selected large occurrence gives the original completed embedding. -/
theorem prefixIndex_readback (i : (PS).ι) :
    (decodeL) ((index) i) = (σ) ((decodeS) i) :=
  (decodeL).apply_symm_apply _

/-- The exact original generator label is preserved across the two prefix charts. -/
theorem prefixIndex_label (i : (PS).ι) : (PS).π i = (PL).π ((index) i) := by
  let v := (decodeS) i
  let smallIndex := indexEquiv d.I.homFamily smallRaw emptySource emptyTarget hSource hTarget j hj
  let x := smallIndex v
  have hS := CellularOriginalClosedPrefixAttachments.SameCofans.label_eq dataS i
  have hL := CellularOriginalClosedPrefixAttachments.SameCofans.label_eq dataL ((index) i)
  have read := prefixIndex_readback d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget j hj i
  have hMid := completedStageLabel d hCell c s t hst k emptySource emptyTarget hSource hTarget
    j hj x
  exact hS.trans ((congrArg _ (smallIndex.symm_apply_apply v).symm).trans
    (hMid.trans ((congrArg _ read.symm).trans hL.symm)))

local notation "labels" => prefixIndex_label d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj

/-- Compare the actual chosen source cofans of the two flattened prefixes. -/
def sourceComparison : (PS).cofan₁.pt ⟶ (PL).cofan₁.pt := source PS PL index labels

/-- Compare the actual chosen target cofans of the two flattened prefixes. -/
def targetComparison : (PS).cofan₂.pt ⟶ (PL).cofan₂.pt := target PS PL index labels

local notation "μ₁" => sourceComparison d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj
local notation "μ₂" => targetComparison d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget j hj

/-- The original coproducts of generating arrows commute on the chosen cofans. -/
theorem generatorComparison : (PS).m ≫ μ₂ = μ₁ ≫ (PL).m :=
  attachingMap_square PS PL index labels

end HomotopicalAlgebra.CellularNestedPrependedPrefixCofanMaps
