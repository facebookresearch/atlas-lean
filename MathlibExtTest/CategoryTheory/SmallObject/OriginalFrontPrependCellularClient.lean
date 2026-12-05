/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.SmallObject.OriginalFrontPrependCellular

open CategoryTheory Limits HomotopicalAlgebra
open CategoryTheory.SmallObject.CellularNormalization
open CategoryTheory.SmallObject.OriginalFrontPrependCellular

universe w w' ν t v u

noncomputable section
set_option autoImplicit false

variable {C : Type u} [Category.{v} C]
  {I : Type t} {A B : I → C} (g : ∀ i, A i ⟶ B i)
  {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  (R : OriginalInnerShape.{w'}) (K : J → OriginalInnerShape.{w'})
  {X Y Z : C} {f : X ⟶ Y} {e : Y ⟶ Z}
  (raw : RelativeCellComplex.{ν} (fun _ : R.carrier => g) f)
  (suffix : TransfiniteCompositionOfShape J e)

example (a : (first g R K raw suffix).Cells) :
    let E := firstCells g R K raw suffix
    E.symm (E a) = a ∧ a.i = (E a).i ∧
      a.ι = eqToHom (congrArg B (firstCells_label g R K raw suffix a)) ≫
        ((E a).ι ≫ suffix.isoBot.inv) :=
  ⟨(firstCells g R K raw suffix).symm_apply_apply a,
    firstCells_label g R K raw suffix a, firstCells_cell g R K raw suffix a⟩

variable (tail : ∀ j : J, RelativeCellComplex.{ν} (fun _ : (K j).carrier => g)
  (suffix.F.map (homOfLE (Order.le_succ j))))
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

example [OrderTop R.carrier] :
    let _ : SuccOrder (Index (blocks R K)) := flatSuccOrder
    let _ : WellFoundedLT (Index (blocks R K)) := lexWellFounded
    (cutoffIso g R K raw suffix tail emptySource emptyTarget hSource hTarget).hom ≫ e =
      (normalized g R K raw suffix tail emptySource emptyTarget hSource hTarget).incl.app
        (vertex (⊥ : WithBot J) (⊤ : R.carrier)) :=
  cutoffIso_hom_comp g R K raw suffix tail emptySource emptyTarget hSource hTarget

example [OrderTop R.carrier] :
    let _ : SuccOrder (Index (blocks R K)) := flatSuccOrder
    Order.succ (cutoff R K) = suffixBottom R K :=
  cutoff_succ R K
