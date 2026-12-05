/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.OriginalWithTopOccurrences

/-!
# Original label and cell maps in the completed endpoint history

The original cells stay in their original fibres. At their successors the only
extra map is the order transport, which disappears in the actual endpoint leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits HomotopicalAlgebra

namespace CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop

universe u v w t ν

section OneAttachment

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  {g : ∀ i, A i ⟶ B i} {P Q P' Q' : C} {f : P ⟶ Q} {f' : P' ⟶ Q'}
  (a : AttachCells.{ν} g f) (e : Arrow.mk f ≅ Arrow.mk f')
  (b : AttachCells.{ν} g f') (h : b = a.ofArrowIso e)
  (x : b.ι) (y : a.ι) (hIndex : cast (congrArg AttachCells.ι h) x = y)

include h hIndex in
/-- The original label is retained by exact transport of the attachment index. -/
theorem transportedAttachment_label : b.π x = a.π y := by
  subst b
  change x = y at hIndex
  subst y
  rfl

/-- The transported attachment retains the original cell and the specified target map. -/
theorem transportedAttachment_cell : b.cell x =
    eqToHom (congrArg B (transportedAttachment_label a e b h x y hIndex)) ≫
      a.cell y ≫ e.hom.right := by
  subst b
  change x = y at hIndex
  subst y
  exact (Category.assoc _ _ _).symm.trans (Category.id_comp _).symm

end OneAttachment

variable {C : Type u} [Category.{v} C]
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y} {I : Type t} {A B : I → C} (g : ∀ i, A i ⟶ B i)
  (r : RelativeCellComplex.{ν} (fun _ : O => g) f)
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local notation "E" => occurrenceEquiv g r emptySource emptyTarget hSource hTarget
local notation "R" => complete g r emptySource emptyTarget hSource hTarget

/-- The cell's generator label is unchanged after adjoining the endpoint. -/
theorem occurrenceEquiv_label (a : r.Cells) : ((E) a).i = a.i := by
  let h := attachment_old g r emptySource emptyTarget hSource hTarget a.j a.hj
  let e := indexEquiv g r emptySource emptyTarget hSource hTarget a.j a.hj
  exact transportedAttachment_label (r.attachCells a.j a.hj)
    (oldStepIso r.toTransfiniteCompositionOfShape a.j a.hj) _ h (e.symm a.k) a.k
      (e.apply_symm_apply a.k)

/-- The old successor's target cast is absorbed by the original endpoint leg. -/
theorem oldStep_endpoint (j : O) (hj : ¬ IsMax j) :
    (oldStepIso r.toTransfiniteCompositionOfShape j hj).hom.right ≫
      (R).incl.app (Order.succ (j : WithTop O)) = r.incl.app (Order.succ j) := by
  let D := (R).F
  let h := WithTop.succ_coe_of_not_isMax hj
  let a : ((Order.succ j : O) : WithTop O) ⟶ Order.succ (j : WithTop O) := eqToHom h.symm
  let b : Order.succ (j : WithTop O) ⟶ (⊤ : WithTop O) := homOfLE le_top
  let d : ((Order.succ j : O) : WithTop O) ⟶ (⊤ : WithTop O) := homOfLE le_top
  change D.map a ≫ D.map b = r.incl.app (Order.succ j)
  have he : a ≫ b = d := Subsingleton.elim _ _
  exact (D.map_comp a b).symm.trans ((congrArg D.map he).trans
    (diagram_topMap (Cocone.mk Y r.incl) (Order.succ j)))

/-- The completed cell has its literal original map into the supplied endpoint. -/
theorem occurrenceEquiv_cell (a : r.Cells) : ((E) a).ι =
    eqToHom (congrArg B
      (occurrenceEquiv_label g r emptySource emptyTarget hSource hTarget a)) ≫ a.ι := by
  let h := attachment_old g r emptySource emptyTarget hSource hTarget a.j a.hj
  let e := indexEquiv g r emptySource emptyTarget hSource hTarget a.j a.hj
  let arrow := oldStepIso r.toTransfiniteCompositionOfShape a.j a.hj
  let m := eqToHom (congrArg B
    (occurrenceEquiv_label g r emptySource emptyTarget hSource hTarget a))
  let p := (R).incl.app (Order.succ (a.j : WithTop O))
  have cell := transportedAttachment_cell (r.attachCells a.j a.hj) arrow _ h
    (e.symm a.k) a.k (e.apply_symm_apply a.k)
  change ((R).attachCells (a.j : WithTop O) (old_notMax a.j)).cell (e.symm a.k) ≫ p =
    m ≫ ((r.attachCells a.j a.hj).cell a.k ≫ r.incl.app (Order.succ a.j))
  have leg := oldStep_endpoint g r emptySource emptyTarget hSource hTarget a.j a.hj
  exact (congrArg (fun k => k ≫ p) cell).trans ((Category.assoc _ _ _).trans
    (congrArg (fun k => m ≫ k) ((Category.assoc _ _ _).trans
      (congrArg (fun k => (r.attachCells a.j a.hj).cell a.k ≫ k) leg))))

end CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop
