/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Limits.OriginalWithTopOccurrences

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
    (e a).j = (a.j : WithTop O) ∧ e.symm (e a) = a :=
  ⟨rfl, (occurrenceEquiv g r emptySource emptyTarget hSource hTarget).symm_apply_apply a⟩

example (j : O) (hj : IsMax j) :
    let R := complete g r emptySource emptyTarget hSource hTarget
    (R.attachCells (j : WithTop O) (old_notMax j)).ι = PEmpty.{ν + 1} :=
  attachment_max_index g r emptySource emptyTarget hSource hTarget j hj

example :
    let R := complete g r emptySource emptyTarget hSource hTarget
    R.isoBot.inv ≫ R.incl.app ⊥ = f :=
  (complete g r emptySource emptyTarget hSource hTarget).fac
