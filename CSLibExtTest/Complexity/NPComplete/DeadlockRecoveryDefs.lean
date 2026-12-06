/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DeadlockRecoveryDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DeadlockRecoveryInstance) :
    deadlockRecoveryDec (bitEncode i) = true ↔ WellFormed i ∧ DeadlockRecoveryFeasible i := by
  simp [deadlockRecoveryDec, bitDecode_bitEncode]

/-- Two processes, each of cost `1` holding one unit of each resource and requesting one more,
on resources of bound `2`; abort budget `K`. -/
private abbrev pairI (b : List ℕ) (K : ℕ) : DeadlockRecoveryInstance :=
  (b, [(1, b.map fun _ => 1, b.map fun _ => 1), (1, b.map fun _ => 1, b.map fun _ => 1)], K)

/-- Aborting the first process frees one unit, which lets the second finish. -/
private theorem pair_feasible (b : List ℕ) (hb : b = [2] ∨ b = [2, 2]) :
    DeadlockRecoveryFeasible (pairI b 1) := by
  rcases hb with rfl | rfl <;>
    exact ⟨{0}, by decide, [1], by decide, by decide, by decide⟩

/-- Without aborting, both processes wait on a resource with no free unit -/
private theorem pair_infeasible_one : ¬ DeadlockRecoveryFeasible (pairI [2] 0) := by
  rintro ⟨A, hA, L, -, hL, hred⟩
  have hA0 : ∀ A : Finset (Fin 2),
      ∑ q ∈ A, cost (pairI [2] 0) q ≤ 0 → A = ∅ := by decide
  obtain rfl := hA0 A hA
  have stuck : ∀ p : Fin 2, ¬ (state (pairI [2] 0)).request p ⟨0, by decide⟩ ≤
      free (pairI [2] 0) ∅ ⟨0, by decide⟩ := by decide
  match L, hL, hred with
  | [], hL, _ => exact absurd ((hL ⟨0, by decide⟩).mpr (Finset.notMem_empty _)) (by simp)
  | p :: _, _, hred => exact stuck p (hred.1 ⟨0, by decide⟩)

/-- `free` gives back the units held by the aborted processes. -/
example : free (pairI [2] 1) {0} ⟨0, by decide⟩ = 1 ∧ free (pairI [2] 1) ∅ ⟨0, by decide⟩ = 0 := by
  decide

/-- Aborting one process recovers from the deadlock with budget `1`. -/
example : deadlockRecoveryDec (bitEncode (pairI [2] 1)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, pair_feasible _ (Or.inl rfl)⟩

/-- With budget `0` nothing is aborted and nothing can proceed. -/
example : WellFormed (pairI [2] 0) ∧ deadlockRecoveryDec (bitEncode (pairI [2] 0)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [deadlockRecoveryDec, bitDecode_bitEncode, pair_infeasible_one]⟩

/-- A process requesting nothing is not deadlocked: it finishes on its own, but well-formedness
requires every process to be blocked. -/
example : DeadlockRecoveryFeasible (([1], [(1, [0], [0])], 0) : DeadlockRecoveryInstance) ∧
    ¬ WellFormed (([1], [(1, [0], [0])], 0) : DeadlockRecoveryInstance) :=
  ⟨⟨∅, by decide, [0], by decide, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- Malformed: the processes hold more than the bound. -/
example : ¬ WellFormed (([1], [(1, [1], [0]), (1, [1], [0])], 0) : DeadlockRecoveryInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : deadlockRecoveryDec [true] = false := by
  have h : bitDecode (α := DeadlockRecoveryInstance) [true] = none := rfl
  simp [deadlockRecoveryDec, h]

end MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery
