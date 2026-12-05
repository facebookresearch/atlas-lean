/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalAttachmentCofanPointTransport
public import MathlibExt.CategoryTheory.Limits.OriginalWithTopCellMaps

/-!
# Transport of an actual characteristic map along attachment charts

A characteristic-map readback uses the equality of the actual attaching
index types and labels. Composing charts uses the very same decoded
occurrence rather than choosing a new point of its generator fibre.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.TransfiniteCompositionOfShape.OriginalWithTop (transportedAttachment_cell)

namespace HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments.SameCofans

universe u v w t

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  {g : ∀ i, A i ⟶ B i} {P Q P' Q' P'' Q'' : C}
  {f : P ⟶ Q} {f' : P' ⟶ Q'} {f'' : P'' ⟶ Q''}
  {a : AttachCells.{w} g f} {b : AttachCells.{w} g f'} {c : AttachCells.{w} g f''}

/-- Each characteristic map compares to the decoded occurrence through the given target map. -/
def CellReadback (h : SameCofans a b) (q : Q ⟶ Q') : Prop :=
  ∀ i, a.cell i ≫ q = eqToHom (congrArg B (h.label_eq i)) ≫ b.cell (h.indexEquiv i)

private theorem cast_chain {U V W : Type w} (h : U = V) (h' : V = W) (i : U) :
    cast (h.trans h') i = cast h' (cast h i) := by
  cases h
  cases h'
  rfl

/-- Composing the actual cofan comparisons decodes the index in two steps. -/
theorem indexEquiv_trans (h : SameCofans a b) (h' : SameCofans b c) (i : a.ι) :
    (h.trans h').indexEquiv i = h'.indexEquiv (h.indexEquiv i) :=
  cast_chain h.1 h'.1 i

private theorem cell_index_cast (c : AttachCells.{w} g f'') {i j : c.ι} (p : i = j) :
    c.cell i = eqToHom (congrArg (fun x => B (c.π x)) p) ≫ c.cell j := by
  cases p
  exact (Category.id_comp _).symm

/-- Characteristic-map readbacks compose with the actual cofan comparisons. -/
theorem CellReadback.trans {h : SameCofans a b} {h' : SameCofans b c} {q : Q ⟶ Q'}
    {q' : Q' ⟶ Q''} (first : h.CellReadback q) (second : h'.CellReadback q') :
    (h.trans h').CellReadback (q ≫ q') := by
  intro i
  let i₁ := h.indexEquiv i
  let i₂ := h'.indexEquiv i₁
  let j := (h.trans h').indexEquiv i
  let e := indexEquiv_trans h h' i
  let s := eqToHom (congrArg B (h.label_eq i))
  let t := eqToHom (congrArg B (h'.label_eq i₁))
  let back := eqToHom (congrArg (fun x => B (c.π x)) e)
  let edge := eqToHom (congrArg B ((h.trans h').label_eq i))
  have castMaps : s ≫ t = edge ≫ back :=
    (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
  have cells : c.cell j = back ≫ c.cell i₂ := cell_index_cast c e
  calc
    _ = (a.cell i ≫ q) ≫ q' := (Category.assoc _ _ _).symm
    _ = (s ≫ b.cell i₁) ≫ q' := congrArg (fun m => m ≫ q') (first i)
    _ = s ≫ b.cell i₁ ≫ q' := Category.assoc _ _ _
    _ = s ≫ t ≫ c.cell i₂ := congrArg (fun m => s ≫ m) (second i₁)
    _ = (s ≫ t) ≫ c.cell i₂ := (Category.assoc _ _ _).symm
    _ = (edge ≫ back) ≫ c.cell i₂ := congrArg (fun m => m ≫ c.cell i₂) castMaps
    _ = edge ≫ back ≫ c.cell i₂ := Category.assoc _ _ _
    _ = _ := congrArg (fun m => edge ≫ m) cells.symm

/-- Transporting an attachment along an arrow isomorphism gives its inverse target readback. -/
theorem ofArrowIso_cellReadback (a : AttachCells.{w} g f) (e : Arrow.mk f ≅ Arrow.mk f') :
    (ofArrowIso_sameCofans a e).CellReadback e.inv.right := by
  intro i
  let h := ofArrowIso_sameCofans a e
  let j := h.indexEquiv i
  let castLabel := eqToHom (congrArg B (h.label_eq i))
  have index : cast (congrArg AttachCells.ι (rfl : a.ofArrowIso e = a.ofArrowIso e)) i = j := rfl
  have cell : (a.ofArrowIso e).cell i = castLabel ≫ a.cell j ≫ e.hom.right :=
    transportedAttachment_cell a e _ rfl i j index
  have back : e.hom.right ≫ e.inv.right = 𝟙 _ := congrArg Arrow.Hom.right e.hom_inv_id
  calc
    _ = (castLabel ≫ a.cell j ≫ e.hom.right) ≫ e.inv.right :=
      congrArg (fun m => m ≫ e.inv.right) cell
    _ = castLabel ≫ a.cell j ≫ e.hom.right ≫ e.inv.right := by simp only [Category.assoc]
    _ = castLabel ≫ a.cell j := congrArg (fun m => castLabel ≫ m)
      ((congrArg (fun m => a.cell j ≫ m) back).trans (Category.comp_id _))

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments.SameCofans
