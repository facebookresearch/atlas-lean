/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixAttachments

/-!
# Index and injection readbacks for retained attaching cofans

The unchanged cofans in a closed prefix keep the same dependent labels and
both injections after decoding the prefix index.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Limits

namespace HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments.SameCofans

universe u v w t

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  {g : ∀ i, A i ⟶ B i}
  {P Q P' Q' : C} {f : P ⟶ Q} {f' : P' ⟶ Q'}
  {a : AttachCells.{w} g f} {b : AttachCells.{w} g f'}

/-- Decode the index by the actual equality of attaching fibres. -/
def indexEquiv (h : SameCofans a b) : a.ι ≃ b.ι := Equiv.cast h.1

private theorem map_decoded {U V : Type w} (p : U = V) {x : U → I} {y : V → I}
    (h : HEq x y) (index : U) : x index = y (cast p index) := by
  subst V
  exact congrFun (eq_of_heq h) index

/-- The decoded index has the same literal generator. -/
theorem label_eq (h : SameCofans a b) (index : a.ι) :
    a.π index = b.π (h.indexEquiv index) :=
  map_decoded h.1 h.2.1 index

private theorem injection_decoded (M : I → C) {U V : Type w} (p : U = V)
    {x : U → I} {y : V → I} (hLabels : HEq x y)
    (source : Cofan (fun j => M (x j))) (target : Cofan (fun j => M (y j)))
    (hCofan : HEq source target) (index : U) :
    HEq (source.inj index) (target.inj (cast p index)) := by
  subst V
  have labels : x = y := eq_of_heq hLabels
  subst y
  have same : source = target := eq_of_heq hCofan
  subst target
  rfl

/-- The first cofan injection is the original injection at the decoded occurrence. -/
theorem sourceInjection (h : SameCofans a b) (index : a.ι) :
    HEq (a.cofan₁.inj index) (b.cofan₁.inj (h.indexEquiv index)) :=
  injection_decoded A h.1 h.2.1 a.cofan₁ b.cofan₁ h.2.2.1 index

/-- The second cofan injection is the original injection at the decoded occurrence. -/
theorem targetInjection (h : SameCofans a b) (index : a.ι) :
    HEq (a.cofan₂.inj index) (b.cofan₂.inj (h.indexEquiv index)) :=
  injection_decoded B h.1 h.2.1 a.cofan₂ b.cofan₂ h.2.2.2.1 index

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments.SameCofans
