/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedCompletedFrontDiagrams
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedRawFrontSubcomplex
public import MathlibExt.CategoryTheory.Limits.OriginalWithTopSelectedStep

/-!
# Original successor cells in the completed nested raw fronts

The completed comparison takes each selected old attachment to the same
original occurrence in the larger front. Its cell square uses the actual
comparison at the transported successor. At an old maximum the completed
step uses the supplied empty batch; the added top is not an attachment stage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open TransfiniteCompositionOfShape.OriginalWithTop
  (complete indexEquiv old_notMax completedIndex completedIndex_readback
   completedIndex_label completedCell_compare attachment_max_index)

namespace HomotopicalAlgebra.CellularNestedCompletedFrontDiagrams

open CellularNestedRawFrontComparison (a smallFront largeFront)
open CellularNestedRawFrontStages (comparisonNat comparisonNat_endpoint)
open CellularNestedRawFrontSubcomplex (stageIndex stageLabel stageCell)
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
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local notation "small" => smallFront d hCell c s t hst k
local notation "large" => largeFront d hCell c s k
local notation "smallCompleted" =>
  complete d.I.homFamily small emptySource emptyTarget hSource hTarget
local notation "largeCompleted" =>
  complete d.I.homFamily large emptySource emptyTarget hSource hTarget
local notation "Δ" => compare d hCell c s t hst k
local notation "q" => CellularNestedRawFrontComparison.comparison d hCell c s t hst k

variable (j : O) (hj : ¬ IsMax j)

local notation "smallIndex" => indexEquiv d.I.homFamily small
  emptySource emptyTarget hSource hTarget j hj
local notation "largeIndex" => indexEquiv d.I.homFamily large
  emptySource emptyTarget hSource hTarget j hj
local notation "originalIndex" => stageIndex d hCell c s t hst k j hj

/-- On an old nonmaximal stage the selected embedding uses the original dependent index. -/
def completedStageIndex :
    ((smallCompleted).attachCells (j : WithTop O) (old_notMax j)).ι ↪
      ((largeCompleted).attachCells (j : WithTop O) (old_notMax j)).ι :=
  completedIndex d.I.homFamily small large emptySource emptyTarget hSource hTarget
    j hj originalIndex

/-- The two successor index charts recover the literal original stage embedding. -/
theorem completedStageIndex_readback
    (x : ((smallCompleted).attachCells (j : WithTop O) (old_notMax j)).ι) :
    (largeIndex) (completedStageIndex d hCell c s t hst k
      emptySource emptyTarget hSource hTarget j hj x) = (originalIndex) ((smallIndex) x) :=
  completedIndex_readback d.I.homFamily small large emptySource emptyTarget hSource hTarget
    j hj originalIndex x

/-- The generator of the selected cell is unchanged. -/
theorem completedStageLabel (x : ((small).attachCells j hj).ι) :
    ((smallCompleted).attachCells (j : WithTop O) (old_notMax j)).π ((smallIndex).symm x) =
      ((largeCompleted).attachCells (j : WithTop O) (old_notMax j)).π
        ((largeIndex).symm ((originalIndex) x)) :=
  completedIndex_label d.I.homFamily small large emptySource emptyTarget hSource hTarget j hj
    originalIndex (stageLabel d hCell c s t hst k j hj) x

/-- The completed successor square compares the actual characteristic cell maps. -/
theorem completedStageCell (x : ((small).attachCells j hj).ι) :
    ((smallCompleted).attachCells (j : WithTop O) (old_notMax j)).cell ((smallIndex).symm x) ≫
      (Δ).app (Order.succ (j : WithTop O)) =
      eqToHom (congrArg (fun p : d.I.toSet => p.1.right)
        (completedStageLabel d hCell c s t hst k emptySource emptyTarget hSource hTarget j hj x)) ≫
        ((largeCompleted).attachCells (j : WithTop O) (old_notMax j)).cell
          ((largeIndex).symm ((originalIndex) x)) :=
  completedCell_compare d.I.homFamily small large emptySource emptyTarget hSource hTarget j hj
    (comparisonNat d hCell c s t hst k) q (comparisonNat_endpoint d hCell c s t hst k)
    originalIndex (stageLabel d hCell c s t hst k j hj) x (stageCell d hCell c s t hst k j hj x)

/-- The actual old-maximal step has the empty index on both sides. -/
theorem completedMaxStep_empty (hmax : IsMax j) :
    ((smallCompleted).attachCells (j : WithTop O) (old_notMax j)).ι = PEmpty.{w + 1} ∧
      ((largeCompleted).attachCells (j : WithTop O) (old_notMax j)).ι = PEmpty.{w + 1} :=
  ⟨attachment_max_index d.I.homFamily small emptySource emptyTarget hSource hTarget j hmax,
   attachment_max_index d.I.homFamily large emptySource emptyTarget hSource hTarget j hmax⟩

end HomotopicalAlgebra.CellularNestedCompletedFrontDiagrams
