/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalAttachmentCellChart

/-!
# Compare the characteristic maps of two charted attachments

A square on the completed steps induces the characteristic-map square on
both original attachments, by their given index and target charts. The
proof cancels only the target chart isomorphism, not a history endpoint leg.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments.SameCofans

universe u v w t

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  {g : ∀ i, A i ⟶ B i} {P Q P' Q' R S R' S' : C}
  {f : P ⟶ Q} {f' : P' ⟶ Q'} {k : R ⟶ S} {k' : R' ⟶ S'}
  {a : AttachCells.{w} g f} {a' : AttachCells.{w} g f'}
  {b : AttachCells.{w} g k} {b' : AttachCells.{w} g k'}

private theorem characteristic_index_cast (a : AttachCells.{w} g f) {i j : a.ι} (h : i = j) :
    a.cell i = eqToHom (congrArg (fun r => B (a.π r)) h) ≫ a.cell j := by
  cases h
  exact (Category.id_comp _).symm

/-- Decode the same selected occurrence on both sides of the actual stage square. -/
theorem cellSquare_of_charts (h : SameCofans a a') (h' : SameCofans b b')
    (smallChart : Q ⟶ Q') (largeChart : S ≅ S')
    (readSmall : h.CellReadback smallChart) (readLarge : h'.CellReadback largeChart.hom)
    (before : Q ⟶ S) (after : Q' ⟶ S')
    (chartSquare : before ≫ largeChart.hom = smallChart ≫ after)
    (i : a.ι) (j : b.ι) (selected : b'.ι) (indexEq : selected = h'.indexEquiv j)
    (label : a.π i = b.π j) (completedLabel : a'.π (h.indexEquiv i) = b'.π selected)
    (cellSquare : a'.cell (h.indexEquiv i) ≫ after =
      eqToHom (congrArg B completedLabel) ≫ b'.cell selected) :
    a.cell i ≫ before = eqToHom (congrArg B label) ≫ b.cell j := by
  apply (cancel_mono largeChart.hom).1
  let castSmall := eqToHom (congrArg B (h.label_eq i))
  let castLarge := eqToHom (congrArg B (h'.label_eq j))
  let castMiddle := eqToHom (congrArg B completedLabel)
  let castLabel := eqToHom (congrArg B label)
  let castIndex := eqToHom (congrArg (fun r => B (b'.π r)) indexEq)
  have hIndex : b'.cell selected = castIndex ≫ b'.cell (h'.indexEquiv j) :=
    characteristic_index_cast b' indexEq
  have hCasts : (castSmall ≫ castMiddle) ≫ castIndex = castLabel ≫ castLarge := by
    rw [eqToHom_trans, eqToHom_trans, eqToHom_trans]
  calc
    _ = a.cell i ≫ before ≫ largeChart.hom := Category.assoc _ _ _
    _ = a.cell i ≫ smallChart ≫ after := congrArg (fun m => a.cell i ≫ m) chartSquare
    _ = (a.cell i ≫ smallChart) ≫ after := (Category.assoc _ _ _).symm
    _ = (castSmall ≫ a'.cell (h.indexEquiv i)) ≫ after :=
      congrArg (fun m => m ≫ after) (readSmall i)
    _ = castSmall ≫ a'.cell (h.indexEquiv i) ≫ after := Category.assoc _ _ _
    _ = castSmall ≫ castMiddle ≫ b'.cell selected :=
      congrArg (fun m => castSmall ≫ m) cellSquare
    _ = castSmall ≫ castMiddle ≫ castIndex ≫ b'.cell (h'.indexEquiv j) :=
      congrArg (fun m => castSmall ≫ castMiddle ≫ m) hIndex
    _ = ((castSmall ≫ castMiddle) ≫ castIndex) ≫ b'.cell (h'.indexEquiv j) := by
      simp only [Category.assoc]
    _ = (castLabel ≫ castLarge) ≫ b'.cell (h'.indexEquiv j) :=
      congrArg (fun m => m ≫ b'.cell (h'.indexEquiv j)) hCasts
    _ = castLabel ≫ castLarge ≫ b'.cell (h'.indexEquiv j) := Category.assoc _ _ _
    _ = castLabel ≫ b.cell j ≫ largeChart.hom :=
      congrArg (fun m => castLabel ≫ m) (readLarge j).symm
    _ = _ := (Category.assoc _ _ _).symm

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments.SameCofans
