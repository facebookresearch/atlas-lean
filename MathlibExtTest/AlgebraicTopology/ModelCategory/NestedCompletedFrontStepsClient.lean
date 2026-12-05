/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedCompletedFrontSteps

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits HomotopicalAlgebra
open TransfiniteCompositionOfShape.OriginalWithTop (complete indexEquiv old_notMax)
open CellularNestedCompletedFrontDiagrams
open CellularNestedRawFrontComparison (smallFront largeFront)
open CellularNestedRawFrontSubcomplex (stageIndex)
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

local notation "S" => smallFront d hCell c s t hst k
local notation "L" => largeFront d hCell c s k
local notation "CS" => complete d.I.homFamily S emptySource emptyTarget hSource hTarget
local notation "CL" => complete d.I.homFamily L emptySource emptyTarget hSource hTarget

variable (j : O) (hj : ¬ IsMax j)

local notation "eS" => indexEquiv d.I.homFamily S emptySource emptyTarget hSource hTarget j hj
local notation "eL" => indexEquiv d.I.homFamily L emptySource emptyTarget hSource hTarget j hj
local notation "σ" => stageIndex d hCell c s t hst k j hj
local notation "Σc" => completedStageIndex d hCell c s t hst k
  emptySource emptyTarget hSource hTarget j hj

/-- The completed old step retains the exact selected index in its dependent fibre. -/
public theorem completed_nested_index_original
    (z : ((CS).attachCells (j : WithTop O) (old_notMax j)).ι) :
    (eL) ((Σc) z) = (σ) ((eS) z) :=
  completedStageIndex_readback d hCell c s t hst k emptySource emptyTarget hSource hTarget j hj z

example (x : ((S).attachCells j hj).ι) :
    ((CS).attachCells (j : WithTop O) (old_notMax j)).cell ((eS).symm x) ≫
      (compare d hCell c s t hst k).app (Order.succ (j : WithTop O)) =
      eqToHom (congrArg (fun p : d.I.toSet => p.1.right)
        (completedStageLabel d hCell c s t hst k emptySource emptyTarget hSource hTarget j hj x)) ≫
        ((CL).attachCells (j : WithTop O) (old_notMax j)).cell ((eL).symm ((σ) x)) :=
  completedStageCell d hCell c s t hst k emptySource emptyTarget hSource hTarget j hj x

example (hmax : IsMax j) :
    ((CS).attachCells (j : WithTop O) (old_notMax j)).ι = PEmpty.{w + 1} ∧
      ((CL).attachCells (j : WithTop O) (old_notMax j)).ι = PEmpty.{w + 1} :=
  completedMaxStep_empty d hCell c s t hst k emptySource emptyTarget hSource hTarget j hmax
