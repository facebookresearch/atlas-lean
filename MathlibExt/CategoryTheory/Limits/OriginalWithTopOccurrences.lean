/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OriginalWithTopRelative

/-!
# Original occurrences after adjoining the whole relative endpoint

The completed history has exactly the original occurrences. The new top is
not a source of attachments, and an old maximum has only an empty attachment.
The correspondence uses actual indices at unchanged old stages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits HomotopicalAlgebra

namespace CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop

universe u v w t ν

variable {C : Type u} [Category.{v} C]
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y} {I : Type t} {A B : I → C} (g : ∀ a, A a ⟶ B a)
  (r : RelativeCellComplex.{ν} (fun _ : O => g) f)
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local notation "R" => complete g r emptySource emptyTarget hSource hTarget

omit [OrderBot O] [SuccOrder O] [WellFoundedLT O] in
/-- Every old vertex in the completed order lies strictly below the added top. -/
theorem old_notMax (j : O) : ¬ IsMax (j : WithTop O) :=
  not_isMax_of_lt (WithTop.coe_lt_top j)

/-- At a nonmaximal old vertex the completed attachment is exactly the transported batch. -/
theorem attachment_old (j : O) (hj : ¬ IsMax j) :
    (R).attachCells (j : WithTop O) (old_notMax j) =
      (r.attachCells j hj).ofArrowIso (oldStepIso r.toTransfiniteCompositionOfShape j hj) := by
  simp only [complete, completeAttachment, WithTop.recTopCoe_coe, dite_eq_right hj]

/-- An old maximum contributes exactly an empty batch to the completed history. -/
theorem attachment_max_index (j : O) (hj : IsMax j) :
    ((R).attachCells (j : WithTop O) (old_notMax j)).ι = PEmpty.{ν + 1} := by
  simp only [complete, completeAttachment, WithTop.recTopCoe_coe, dite_eq_left hj]
  rfl

/-- At a genuine old successor the entire original index, not only its label, is retained. -/
def indexEquiv (j : O) (hj : ¬ IsMax j) :
    ((R).attachCells (j : WithTop O) (old_notMax j)).ι ≃ (r.attachCells j hj).ι :=
  Equiv.cast (congrArg (fun a => a.ι)
    (attachment_old g r emptySource emptyTarget hSource hTarget j hj))

/-- Place an original occurrence at the same coerced old stage and index. -/
def toCompleted (a : r.Cells) : (R).Cells where
  j := (a.j : WithTop O)
  hj := old_notMax a.j
  k := (indexEquiv g r emptySource emptyTarget hSource hTarget a.j a.hj).symm a.k

/-- Read a completed occurrence using the actual old fibre, eliminating both empty cases. -/
def toOriginal (a : (R).Cells) : r.Cells := by
  rcases a with ⟨j, hj, k⟩
  cases j with
  | top => exact (hj isMax_top).elim
  | coe j =>
    classical
    by_cases h : IsMax j
    · exact (cast (attachment_max_index g r emptySource emptyTarget hSource hTarget j h) k).elim
    · exact ⟨j, h, indexEquiv g r emptySource emptyTarget hSource hTarget j h k⟩

/-- The two maps identify the whole original occurrence types. -/
def occurrenceEquiv : r.Cells ≃ (R).Cells where
  toFun := toCompleted g r emptySource emptyTarget hSource hTarget
  invFun := toOriginal g r emptySource emptyTarget hSource hTarget
  left_inv := by
    rintro ⟨j, hj, k⟩
    simp only [toCompleted, toOriginal, WithTop.recTopCoe_coe, dite_eq_right hj,
      Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨j, hj, k⟩
    cases j with
    | top => exact (hj isMax_top).elim
    | coe j =>
      classical
      by_cases h : IsMax j
      · exact (cast (attachment_max_index g r emptySource emptyTarget hSource hTarget j h) k).elim
      · let e := indexEquiv g r emptySource emptyTarget hSource hTarget j h
        have hBack : toOriginal g r emptySource emptyTarget hSource hTarget
            ⟨(j : WithTop O), hj, k⟩ = ⟨j, h, e k⟩ := by
          simp only [toOriginal, WithTop.recTopCoe_coe, dite_eq_right h]
          rfl
        change toCompleted g r emptySource emptyTarget hSource hTarget
          (toOriginal g r emptySource emptyTarget hSource hTarget ⟨(j : WithTop O), hj, k⟩) = _
        rw [hBack]
        exact congrArg (fun a => (⟨(j : WithTop O), hj, a⟩ : (R).Cells))
          (e.symm_apply_apply k)

end CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop
