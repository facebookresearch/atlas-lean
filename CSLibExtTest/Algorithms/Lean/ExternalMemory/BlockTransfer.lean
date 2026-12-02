/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.ExternalMemory.SortingPolicy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Controls for the single-disk block-transfer model -/

namespace Cslib.Algorithms.ExternalMemory.Tests

private def cfg : Config := ⟨4, 2, 2, by decide, by decide, by decide⟩

private def offset (i : Fin 2) : Fin cfg.block := i
private def slot (i : Fin 2) : Fin cfg.memory := i

/-- The window begins at 1, not a multiple of its width 2. -/
private def unaligned : Window cfg :=
  ⟨1, 2, ⟨offset, fun _ _ h => h⟩, ⟨slot, fun _ _ h => h⟩⟩

example : unaligned.address (0 : Fin 2) = 1 ∧ unaligned.address (1 : Fin 2) = 2 := by decide
example (w : Window cfg) : w.count ≤ 2 := w.count_le

private def numbered : Stores cfg ℕ := file cfg fun i => i.val
private def copied : Stores cfg ℕ := ⟨fun i => some (i.val + 1), numbered.disk⟩

private theorem legal_copy : Input unaligned false numbered copied := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro j hj
    exact False.elim (hj (show Fin 2 from j) rfl)
  · intro i
    rfl
  · intro j _
    rfl

example : Run 1 numbered copied := .input unaligned false (.nil _) legal_copy

/-- The physical copy is not a simple move: its source at address 1 is still occupied. -/
example : ¬ SimpleInput unaligned numbered copied := by
  intro h
  have := h.1.2.2.1 (0 : Fin 2)
  change some (1 : ℕ) = none at this
  contradiction

private def moved : Stores cfg ℕ :=
  ⟨copied.ram, fun j => if j = 1 ∨ j = 2 then none else numbered.disk j⟩

example : SimpleInput unaligned numbered moved := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · exact legal_copy.1
  · exact legal_copy.2.1
  · intro i
    fin_cases i <;> rfl
  · intro j hj
    have h₁ := hj (0 : Fin 2)
    have h₂ := hj (1 : Fin 2)
    change 1 ≠ j at h₁
    change 2 ≠ j at h₂
    simp [moved, Ne.symm h₁, Ne.symm h₂]

/-- Merely switching the asserted `erase` flag cannot turn that move into a copy. -/
example : ¬ Input unaligned false numbered moved := by
  intro h
  have := h.2.2.1 (1 : Fin 2)
  change none = some (2 : ℕ) at this
  contradiction

/-- RAM-only actions cost zero, but cannot import a record when memory was initially empty. -/
example : ¬ Internal numbered copied := by
  intro h
  have := h.2 (0 : Fin 2) 1 rfl
  obtain ⟨i, hi⟩ := this
  exact nomatch hi

example (x y : Fin cfg.records → ℕ) (h : x ≠ y) : ¬ Routes cfg x y 0 :=
  fun r => h r.eq_of_zero.symm

private def inc : Fin cfg.memory → Option (Fin cfg.records) := fun i => some ⟨i.val, by
  have := i.isLt; change i.val < 2 at this; change i.val < 4; omega⟩
private def shifted : Fin cfg.memory → Option (Fin cfg.records) := fun i => some ⟨i.val + 1, by
  have := i.isLt; change i.val < 2 at this; change i.val + 1 < 4; omega⟩

/-- The ranks differ but their order and occupancy coincide. A comparison policy cannot tell
these memories apart, whereas a policy observing the ranks can. -/
example : inc ≠ shifted := by
  intro h
  have := congrFun h (0 : Fin 2)
  exact (by decide : inc (0 : Fin 2) ≠ shifted (0 : Fin 2)) this

example : comparisons cfg inc = comparisons cfg shifted := by
  apply Prod.ext
  · funext i
    rfl
  · funext i j
    change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> rfl

example : average cfg (fun _ => 5) = 5 := by
  classical
  unfold average
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
  have hc : (Fintype.card (Equiv.Perm (Fin cfg.records)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp

example : worst cfg (fun _ => 5) = 5 := by simp [worst]

end Cslib.Algorithms.ExternalMemory.Tests
