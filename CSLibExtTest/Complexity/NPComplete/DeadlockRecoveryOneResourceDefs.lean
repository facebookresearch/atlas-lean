/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DeadlockRecoveryOneResourceDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockRecoveryOneResource

open MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery
  (DeadlockRecoveryInstance numResources DeadlockRecoveryFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DeadlockRecoveryInstance) :
    deadlockRecoveryOneResourceDec (bitEncode i) = true ↔
      WellFormed i ∧ DeadlockRecoveryFeasible i := by
  simp [deadlockRecoveryOneResourceDec, bitDecode_bitEncode]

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
      ∑ q ∈ A, DeadlockRecovery.cost (pairI [2] 0) q ≤ 0 → A = ∅ := by decide
  obtain rfl := hA0 A hA
  have stuck : ∀ p : Fin 2, ¬ (DeadlockRecovery.state (pairI [2] 0)).request p ⟨0, by decide⟩ ≤
      DeadlockRecovery.free (pairI [2] 0) ∅ ⟨0, by decide⟩ := by decide
  match L, hL, hred with
  | [], hL, _ => exact absurd ((hL ⟨0, by decide⟩).mpr (Finset.notMem_empty _)) (by simp)
  | p :: _, _, hred => exact stuck p (hred.1 ⟨0, by decide⟩)

/-- With one resource, aborting one process recovers with budget `1`. -/
example : deadlockRecoveryOneResourceDec (bitEncode (pairI [2] 1)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold DeadlockRecovery.WellFormed; decide, rfl⟩,
    pair_feasible _ (Or.inl rfl)⟩

/-- With budget `0` the decision problem rejects the well-formed single-resource deadlock. -/
example : WellFormed (pairI [2] 0) ∧
    deadlockRecoveryOneResourceDec (bitEncode (pairI [2] 0)) = false :=
  ⟨⟨by unfold DeadlockRecovery.WellFormed; decide, rfl⟩,
    by simp [deadlockRecoveryOneResourceDec, bitDecode_bitEncode, pair_infeasible_one]⟩

/-- The same deadlock over two resources is a recoverable instance of the parent, but the
restriction to one resource rejects it. -/
example : DeadlockRecovery.WellFormed (pairI [2, 2] 1) ∧ DeadlockRecoveryFeasible (pairI [2, 2] 1) ∧
    deadlockRecoveryOneResourceDec (bitEncode (pairI [2, 2] 1)) = false := by
  have hw : ¬ WellFormed (pairI [2, 2] 1) := fun h => absurd h.2 (by decide)
  exact ⟨by unfold DeadlockRecovery.WellFormed; decide, pair_feasible _ (Or.inr rfl),
    by simp [deadlockRecoveryOneResourceDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : deadlockRecoveryOneResourceDec [true] = false := by
  have h : bitDecode (α := DeadlockRecoveryInstance) [true] = none := rfl
  simp [deadlockRecoveryOneResourceDec, h]

end MetaMathlibExt.Complexity.NPComplete.DeadlockRecoveryOneResource
