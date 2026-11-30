/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.FunctionalDependenceLogic

namespace LFDTest

open LFD

private inductive Symbol : ℕ → Type
  | unary : Symbol 1

private def interp : ∀ {n : ℕ}, Symbol n → (Fin n → Bool) → Prop
  | _, .unary, xs => xs 0 = true

private def diagonal : Model Bool Symbol Bool where
  nonempty := ⟨false⟩
  interp := interp
  admissible := {s | s false = s true}

private def full : Model Bool Symbol Bool where
  nonempty := ⟨false⟩
  interp := interp
  admissible := Set.univ

private def start : diagonal.admissible := ⟨fun _ ↦ false, rfl⟩
private def fullStart : full.admissible := ⟨fun _ ↦ false, Set.mem_univ _⟩

private theorem falseAtTrue (t : diagonal.admissible)
    (h : Set.EqOn start.val t.val (↑({false} : Finset Bool) : Set Bool)) :
    false = t.val true :=
  (h (show false ∈ (↑({false} : Finset Bool) : Set Bool) by simp)).trans t.property

private def dependence : Formula Bool Symbol false := .depend {false} true

example : Formula.realize diagonal start dependence := by
  intro t ht
  exact falseAtTrue t ht

example : ¬ Formula.realize full fullStart dependence := by
  intro h
  let t : full.admissible := ⟨id, Set.mem_univ _⟩
  have ht : Set.EqOn fullStart.val t.val (↑({false} : Finset Bool) : Set Bool) := by
    intro x hx
    have hx0 : x = false := by simpa using hx
    subst x
    rfl
  exact Bool.noConfusion (h t ht)

private def negUnary : Formula Bool Symbol false := .neg (.atom .unary (fun _ ↦ true))

example : Formula.realize diagonal start (.modal {false} negUnary) := by
  intro t ht htTrue
  exact Bool.noConfusion ((falseAtTrue t ht).trans htTrue)

example : ¬ Formula.realize diagonal start (.modal ∅ negUnary) := by
  intro h
  let t : diagonal.admissible := ⟨fun _ ↦ true, rfl⟩
  exact ((Formula.realize_modal_empty diagonal start negUnary).1 h t) rfl

-- On the diagonal, fixing `false` loses the attainable value `true` of the other variable.
example : ¬ Formula.realize diagonal start (.independent {false} true) := by
  intro h
  let Y : Set Bool := {true}
  change diagonal.information start ↑({false} : Finset Bool) Y =
    diagonal.information start ∅ Y at h
  let witness : Y → Bool := fun _ ↦ true
  have hit : witness ∈ diagonal.information start ∅ Y :=
    ⟨fun _ ↦ true, ⟨rfl, by simp [Set.EqOn]⟩, rfl⟩
  rw [← h] at hit
  obtain ⟨t, ⟨ht, hagree⟩, hY⟩ := hit
  have hvalue : t true = true := congrFun hY ⟨true, by simp [Y]⟩
  exact Bool.noConfusion ((falseAtTrue ⟨t, ht⟩ hagree).trans hvalue)

end LFDTest
