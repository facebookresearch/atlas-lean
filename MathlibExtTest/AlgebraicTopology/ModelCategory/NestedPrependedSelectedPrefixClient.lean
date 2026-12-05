/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedSelectedPrefix



noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular

namespace HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams

open CellularOriginalClosedPrefixDiagram (prefixDiagram prefixDiagram_eq prefixDiagram_top_chart)
open CellularOriginalPrependedCutoffCells (history rawCutoff)
open EffectiveCellularSubcomplexExtension (prefixComplex)
open EffectiveCellularSubcomplexContainment (SupportLE)
open CellularNestedRawFrontComparison (a smallFront largeFront)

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

local notation "smallRaw" => smallFront d hCell c s t hst k
local notation "largeRaw" => largeFront d hCell c s k
open CellularOriginalClosedPrefixAttachments (reindexedPrefix reindexedPrefix_oldMax_empty)
open CellularNestedPrependedPrefixCofanMaps (prefixIndex)
open TransfiniteCompositionOfShape.OriginalWithTop (old_notMax)

local notation "S" => reindexedPrefix d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "L" => reindexedPrefix d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "T" => selectedPrefix d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget
local notation "δ" => reindexedCompare d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget
local notation "chartS" => CellularOriginalPrependedClosedPrefix.chart d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "chartL" => CellularOriginalPrependedClosedPrefix.chart d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "q" => CellularNestedRawFrontComparison.comparison d hCell c s t hst k
local notation "selected" => prefixIndex d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget

example : (T).complex = S := rfl
example : (T).comparison = δ := rfl

example (j : WithTop O) :
    (S).incl.app j ≫ (T).inclusion = (δ).app j ≫ (L).incl.app j :=
  (T).comparison_endpoint j

example : (S).isoBot.inv ≫ (δ).app ⊥ = (L).isoBot.inv :=
  (T).comparison_bot

example : (T).inclusion ≫ (chartL).hom = (chartS).hom ≫ q :=
  prefixInclusion_chart d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget

example (j : O) (hj : ¬ IsMax j) :
    (T).cellIndex (j : WithTop O) (old_notMax j) = selected j hj :=
  selectedPrefix_index_old d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget j hj

example (j : O) (hmax : IsMax j) :
    IsEmpty (((T).complex.attachCells (j : WithTop O) (old_notMax j)).ι) :=
  reindexedPrefix_oldMax_empty d KS smallRaw suffixS tailS
    emptySource emptyTarget hSource hTarget j hmax

/-- The genuine subcomplex record reads the same selected cell before the endpoint. -/
public theorem selected_prefix_cell_at_stage (j : O)
    (i : ((S).attachCells (j : WithTop O) (old_notMax j)).ι) :
    ((S).attachCells (j : WithTop O) (old_notMax j)).cell i ≫
      (δ).app (Order.succ (j : WithTop O)) =
      eqToHom (congrArg (fun p : d.I.toSet => p.1.right)
        ((T).label_eq (j : WithTop O) (old_notMax j) i)) ≫
        ((L).attachCells (j : WithTop O) (old_notMax j)).cell
          ((T).cellIndex (j : WithTop O) (old_notMax j) i) := by
  exact (T).cell_eq (j : WithTop O) (old_notMax j) i

end HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams
