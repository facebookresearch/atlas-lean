/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.JointDecisionLeafLabelRepair
public meta import MathlibExt.Complexity.JointDecisionLeafLabelRepair

import Mathlib.Algebra.Order.BigOperators.Group.Finset

open LeafRepair
private def old : Bool ⊕ Bool → Bool := Sum.elim id (!·)
#guard bill (fun _ => 1) old (fun _ => false) == 2
#guard bill (fun _ => 0) old (fun _ => true) == 0
private def repaired : Bool ⊕ Bool → Bool := Sum.elim (fun _ => true) (!·)
#guard bill (fun _ => 1) old repaired == 1
example : ∃ g : Key (fun x : Bool => x) (fun _ : Bool => false) → Bool,
    repaired=g ∘ Quotient.mk _ :=
  ((optimum (fun x : Bool => x) (fun _ : Bool => false) (fun _ => 1) old).1 repaired).1 (by decide)
example : ¬∃ f : Bool ⊕ Bool → Bool,(∀ x : Bool,f (.inl x)=f (.inr false)) ∧
    bill (fun _ => 1) old f=0 := by
  rintro ⟨f,agree,zero⟩
  have same (v) : f v=old v := by
    have h : (if f v=old v then 0 else 1)≤bill (fun _ => 1) old f :=
      Finset.single_le_sum (f:=fun a => if f a=old a then 0 else 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v)
    rw [zero] at h; by_contra ne; simp [ne] at h
  have no := (same (.inl false)).symm.trans ((agree false).trans (same (.inr false)))
  exact Bool.noConfusion no
