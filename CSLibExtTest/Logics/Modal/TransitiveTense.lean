/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.TransitiveTense

namespace Cslib.Modal.Tense.Tests

open Cslib.Logic.Modal

private def edge (x y : Fin 2) : Prop := x = 0 ∧ y = 1
private def atZero (x : Fin 2) (_a : ℕ) : Prop := x = 0
private def p : Formula := .atom 0

-- Backwards and forwards are different at the same endpoint of a directed edge.
example : Satisfies (model edge atZero) 1 (dia .past p) :=
  (satisfies_dia edge atZero 1 .past p).mpr ⟨0, ⟨rfl, rfl⟩, rfl⟩

example : ¬ Satisfies (model edge atZero) 1 (dia .future p) := by
  intro h
  obtain ⟨_, hr, _⟩ := (satisfies_dia edge atZero 1 .future p).mp h
  exact (by decide : (1 : Fin 2) ≠ 0) hr.1

example : Satisfies (model edge atZero) 1 (box .past p) :=
  (satisfies_box edge atZero 1 .past p).mpr fun _ h => h.1

example : Satisfies (model edge atZero) 1 (box .future (⊥ : Formula)) :=
  (satisfies_box edge atZero 1 .future _).mpr fun _ h => (by decide : (1 : Fin 2) ≠ 0) h.1
    |>.elim

private def step (x y : Fin 3) : Prop := x.val + 1 = y.val
private def atLast (x : Fin 3) (_a : ℕ) : Prop := x = 2

-- A length-two path is not enough for the conclusion if the relation misses its shortcut.
example : ¬ Valid step (axiom4 p) := by
  intro h
  have h₂ : Satisfies (model step atLast) 0 (dia .future (dia .future p)) :=
    (satisfies_dia step atLast 0 .future _).mpr
      ⟨1, rfl, (satisfies_dia step atLast 1 .future p).mpr ⟨2, rfl, rfl⟩⟩
  rcases h atLast 0 with hneg | h₁
  · exact hneg h₂
  · obtain ⟨x, hx, hxP⟩ := (satisfies_dia step atLast 0 .future p).mp h₁
    change x = 2 at hxP
    subst x
    change 1 = 2 at hx
    omega

example : axiom4 p ∈ k4t.theorems := Derivable.axiom (Or.inr ⟨p, rfl⟩)

example : Valid (· ≤ · : ℕ → ℕ → Prop) (axiom4 p) :=
  k4t_sound (R := (· ≤ · : ℕ → ℕ → Prop)) (fun {_ _ _} h₁ h₂ => Nat.le_trans h₁ h₂)
    (Derivable.axiom (Or.inr ⟨p, rfl⟩))

example : (kt.extend {p}).theorems ⊇ kt.theorems := fun _ hp => Derivable.axiom (Or.inl hp)

example : p ∈ (kt.extend {p}).theorems := Derivable.axiom (Or.inr (Set.mem_singleton _))

example : kt.IsConsistent := by
  intro h
  have hv := Derivable.valid (fun (_ _ : Unit) => False) (by simp) h
  exact hv (fun _ _ => False) ()

example : code (dia .future p) ≠ code (dia .past p) := by
  intro h
  have he := code_injective h
  cases he

example : ¬ Over 1 (dia .past (.atom 1)) := by
  intro h
  have bad : (1 : ℕ) < 1 := h PUnit.unit
  omega

-- Adding a new axiom enlarges the set of theorems, not just the set of modal axioms.
example : kt ∉ (kt.extend {p}).normalExtensions := by
  intro h
  have hp : p ∈ kt.theorems := h (Derivable.axiom (Or.inr (Set.mem_singleton _)))
  have hv := Derivable.valid (fun (_ _ : Unit) => False) (by simp) hp
  exact hv (fun _ _ => False) ()

example : substitute (fun _ => .atom 2) (dia .past p) = dia .past (.atom 2) := rfl

end Cslib.Modal.Tense.Tests
