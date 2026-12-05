/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.SmallObject.OriginalOutsideNormalizationReadbacks

open CategoryTheory Limits HomotopicalAlgebra
open CategoryTheory.SmallObject CellularNormalization
open NormalizedOriginalOccurrenceEquiv (occurrenceEquiv used)

universe w w' ν t u v

noncomputable section
set_option autoImplicit false

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
  {K : J → Type w'} [∀ j, LinearOrder (K j)] [∀ j, SuccOrder (K j)]
  [∀ j, OrderBot (K j)] [∀ j, WellFoundedLT (K j)]
  {I : Type t} {A B : I → C} (g : ∀ i, A i ⟶ B i)
  {X Y : C} {f : X ⟶ Y} (outer : TransfiniteCompositionOfShape J f)
  (inner : ∀ j, RelativeCellComplex.{ν} (fun _ : K j => g)
    (outer.F.map (homOfLE (Order.le_succ j))))
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local instance : WellFoundedLT (Index K) := lexWellFounded
local instance : SuccOrder (Index K) := flatSuccOrder

public theorem original_occurrence_inverse_cell (a : Σ j, (inner j).Cells) :
    let _ : WellFoundedLT (Index K) := lexWellFounded
    let _ : SuccOrder (Index K) := flatSuccOrder
    let E := occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget
    let h := OriginalOutsideNormalizationReadbacks.inverse_label g outer inner
      emptySource emptyTarget hSource hTarget a
    E (E.symm a) = a ∧ (E.symm a).j = vertex a.1 a.2.j ∧
      (E.symm a).ι = eqToHom (congrArg B h) ≫ a.2.ι ≫ outer.incl.app (Order.succ a.1) :=
  ⟨(occurrenceEquiv g outer inner emptySource emptyTarget hSource hTarget).apply_symm_apply a,
    rfl, OriginalOutsideNormalizationReadbacks.inverse_cell g outer inner
      emptySource emptyTarget hSource hTarget a⟩
