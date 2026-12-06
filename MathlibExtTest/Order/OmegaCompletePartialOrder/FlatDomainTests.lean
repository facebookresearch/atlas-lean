/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.OmegaCompletePartialOrder.FlatDomain

/-!
# Tests for flat domains

* An ω-chain of `Part ℕ` reaches its supremum.
* A monotone unary map bundled by `flat₁` computes at a defined and at an undefined argument.
* A map of three flat arguments bundled by `flat₃` computes.
-/

open OmegaCompletePartialOrder

private theorem succ_monotone : Monotone (Part.map Nat.succ) :=
  Part.monotone_of_none_le fun _ => by simp only [Part.map_none]; exact bot_le

example (c : Chain (Part ℕ)) : ∃ N, ∀ n ≥ N, c n = ωSup c :=
  Part.exists_forall_eq_ωSup c

example : flat₁ (Part.map Nat.succ) succ_monotone (Part.some 2) = Part.some 3 := by
  show Part.map Nat.succ (Part.some 2) = Part.some 3
  simp

example : flat₁ (Part.map Nat.succ) succ_monotone Part.none = Part.none := by
  show Part.map Nat.succ Part.none = Part.none
  simp

example (h₁ h₂ h₃) :
    flat₃ (fun (x y z : Part ℕ) => x) h₁ h₂ h₃ (Part.some 1) Part.none (Part.some 2) =
      Part.some 1 :=
  flat₃_apply _ h₁ h₂ h₃ _ _ _
