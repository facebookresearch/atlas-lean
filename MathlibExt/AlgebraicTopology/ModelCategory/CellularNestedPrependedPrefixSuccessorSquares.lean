/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedPrefixDiagrams
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixSuccessorChart

/-!
# The comparison on the actual successor arrows of two named closed prefixes

The chosen prefix attachments have successor arrows on different orders.
Transport each actual successor arrow to its completed raw order, apply the
original nested completed comparison, and transport back to the larger
prefix. The source component is the given reindexed comparison, and the
target component reads back to the original completed successor component.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization
open OriginalSuccessorReindexing (step)

namespace HomotopicalAlgebra.CellularNestedPrependedPrefixSuccessorSquares

open CellularOriginalPrependedCutoffCells (rawComplete)
open CellularOriginalClosedPrefixAttachments (prefixAttachment prefixSuccessorStepIso)
open CellularNestedRawFrontComparison (a smallFront largeFront)
open CellularNestedPrependedPrefixDiagrams (reindexedCompare)
open EffectiveCellularSubcomplexContainment (SupportLE)

universe u v w t ν

/-- The actual stage map belonging to this chosen attachment record. -/
abbrev attachingArrow {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
    {g : ∀ i, A i ⟶ B i} {U V : C} {f : U ⟶ V} (_ : AttachCells.{ν} g f) : Arrow C :=
  Arrow.mk f

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local notation "smallRaw" => smallFront d hCell c s t hst k
local notation "largeRaw" => largeFront d hCell c s k
local notation "CS" => rawComplete d.I smallRaw emptySource emptyTarget hSource hTarget
local notation "CL" => rawComplete d.I largeRaw emptySource emptyTarget hSource hTarget
local notation "Δ" => CellularNestedCompletedFrontDiagrams.compare d hCell c s t hst k

/-- The literal successor square supplied by the completed nested comparison. -/
def completedStepSquare (j : WithTop O) :
    Arrow.mk (step (CS).F j) ⟶ Arrow.mk (step (CL).F j) :=
  Arrow.homMk' ((Δ).app j) ((Δ).app (Order.succ j))
    ((Δ).naturality (homOfLE (Order.le_succ j))).symm

variable {JS JL : Type w} [LinearOrder JS] [OrderBot JS] [SuccOrder JS] [WellFoundedLT JS]
  [LinearOrder JL] [OrderBot JL] [SuccOrder JL] [WellFoundedLT JL]
  (KS : JS → OriginalInnerShape.{w}) (KL : JL → OriginalInnerShape.{w})
  {ZS ZL : C} {eS : pushout (a d hCell c s t hst) k ⟶ ZS} {eL : pushout s.inclusion k ⟶ ZL}
  (suffixS : TransfiniteCompositionOfShape JS eS) (suffixL : TransfiniteCompositionOfShape JL eL)
  (tailS : ∀ j : JS, RelativeCellComplex.{w} (fun _ : (KS j).carrier => d.I.homFamily)
    (suffixS.F.map (homOfLE (Order.le_succ j))))
  (tailL : ∀ j : JL, RelativeCellComplex.{w} (fun _ : (KL j).carrier => d.I.homFamily)
    (suffixL.F.map (homOfLE (Order.le_succ j))))
  (j : WithTop O) (hj : ¬ IsMax j)

local notation "PS" => prefixAttachment d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget j hj
local notation "PL" => prefixAttachment d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget j hj
local notation "αS" => prefixSuccessorStepIso d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget j
local notation "αL" => prefixSuccessorStepIso d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget j
local notation "δ" => reindexedCompare d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget

/-- Compare the successor arrows of the actual two chosen prefix attachments. -/
def prefixStageSquare : attachingArrow PS ⟶ attachingArrow PL :=
  (αS).hom ≫ completedStepSquare d hCell c s t hst k emptySource emptyTarget hSource hTarget j ≫
    (αL).inv

local notation "σ" => prefixStageSquare d hCell c s t hst k emptySource emptyTarget hSource hTarget
  KS KL suffixS suffixL tailS tailL j hj

/-- The square uses the given reindexed comparison at the actual source vertex. -/
theorem prefixStageSquare_source : (σ).left = (δ).app j := rfl

/-- The target square reads back to the original completed successor component. -/
theorem prefixStageSquare_target :
    (σ).right ≫ (αL).hom.right = (αS).hom.right ≫ (Δ).app (Order.succ j) := by
  let first := (αS).hom.right
  let last := (Δ).app (Order.succ j)
  let e := αL
  have cancel : e.inv.right ≫ e.hom.right = 𝟙 _ :=
    congrArg Arrow.Hom.right e.inv_hom_id
  change (first ≫ last ≫ e.inv.right) ≫ e.hom.right = first ≫ last
  exact (Category.assoc _ _ _).trans
    (congrArg (fun m => first ≫ m) ((Category.assoc _ _ _).trans
      ((congrArg (fun m => last ≫ m) cancel).trans (Category.comp_id _))))

end HomotopicalAlgebra.CellularNestedPrependedPrefixSuccessorSquares
