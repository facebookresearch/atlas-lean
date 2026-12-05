/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Limits.OriginalWithTopCellMaps

open CategoryTheory Limits HomotopicalAlgebra TransfiniteCompositionOfShape.OriginalWithTop

universe u v w t ν

noncomputable section
set_option autoImplicit false

variable {C : Type u} [Category.{v} C]
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y} {I : Type t} {A B : I → C} (g : ∀ a, A a ⟶ B a)
  (r : RelativeCellComplex.{ν} (fun _ : O => g) f)
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)


example (a : r.Cells) :
    let e := occurrenceEquiv g r emptySource emptyTarget hSource hTarget
    let h := occurrenceEquiv_label g r emptySource emptyTarget hSource hTarget a
    (e a).j = (a.j : WithTop O) ∧ (e a).i = a.i ∧
      (e a).ι = eqToHom (congrArg B h) ≫ a.ι :=
  ⟨rfl, occurrenceEquiv_label g r emptySource emptyTarget hSource hTarget a,
    occurrenceEquiv_cell g r emptySource emptyTarget hSource hTarget a⟩

example (a : (complete g r emptySource emptyTarget hSource hTarget).Cells) :
    let e := occurrenceEquiv g r emptySource emptyTarget hSource hTarget
    e (e.symm a) = a :=
  (occurrenceEquiv g r emptySource emptyTarget hSource hTarget).apply_symm_apply a
