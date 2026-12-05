/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalAttachmentCellChart

/-!
# Characteristic maps under equality of the successor target

When successor charts are transports by equality, their characteristic maps
can be compared as dependent functions. The homogeneous readback still
uses the actual index decoder, the actual label cast, and the target chart.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Limits

namespace HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments.SameCofans

universe u v w t

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  {g : ∀ i, A i ⟶ B i} {P Q P' Q' : C} {f : P ⟶ Q} {f' : P' ⟶ Q'}
  {a : AttachCells.{w} g f} {b : AttachCells.{w} g f'}

private theorem dependentCell_eq (B : I → C) {U V : Type w} (indices : U = V)
    {left : U → I} {right : V → I} (labels : HEq left right)
    {Q Q' : C} (objects : Q = Q') (x : ∀ i, B (left i) ⟶ Q)
    (y : ∀ i, B (right i) ⟶ Q') (cells : HEq x y)
    (i : U) (label : left i = right (cast indices i)) :
    x i ≫ eqToHom objects = eqToHom (congrArg B label) ≫ y (cast indices i) := by
  subst V
  subst Q'
  have sameLabels : left = right := eq_of_heq labels
  subst right
  have sameCells : x = y := eq_of_heq cells
  subst y
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The characteristic-cell family survives transport by an equality at the target. -/
theorem cellHEq_ofArrowIso (a : AttachCells.{w} g f) (e : Arrow.mk f ≅ Arrow.mk f')
    (p : Q = Q') (he : e.hom.right = eqToHom p) :
    HEq (fun i => (a.ofArrowIso e).cell i) (fun i => a.cell i) := by
  have postcompose (p : Q = Q') : HEq (fun i => a.cell i ≫ eqToHom p) (fun i => a.cell i) := by
    cases p
    exact heq_of_eq (funext (fun _ => Category.comp_id _))
  have formula : (fun i => (a.ofArrowIso e).cell i) = fun i => a.cell i ≫ eqToHom p := by
    funext i
    change (a.cofan₂.inj i ≫ (a.g₂ ≫ e.hom.right)) = a.cell i ≫ eqToHom p
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun m => a.cell i ≫ m) he)
  exact (heq_of_eq formula).trans (postcompose p)

/-- The actual target chart and the cofan decoder give the ordinary typed cell equation. -/
theorem cellReadback_of_heq (h : SameCofans a b) (q : Q ⟶ Q') (p : Q = Q')
    (chart : q = eqToHom p) (cells : HEq (fun i => a.cell i) (fun i => b.cell i)) :
    h.CellReadback q := by
  intro i
  exact (congrArg (fun m => a.cell i ≫ m) chart).trans
    (dependentCell_eq B h.1 h.2.1 p (fun j => a.cell j) (fun j => b.cell j) cells i (h.label_eq i))

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments.SameCofans
