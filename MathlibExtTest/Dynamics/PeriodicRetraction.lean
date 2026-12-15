/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.PeriodicRetraction

open Function

private def toggle : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | _ + 2 => 0

private theorem small (x : ℕ) : toggle x ∈ ({0, 1} : Finset ℕ) := by
  cases x with
  | zero => simp [toggle]
  | succ x => cases x <;> simp [toggle]

private theorem covers (x : ℕ) (hx : x ∈ periodicPts toggle) : x ∈ ({0, 1} : Finset ℕ) := by
  obtain ⟨p, hp, returns⟩ := mem_periodicPts.mp hx
  cases p with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ p =>
    change toggle^[p.succ] x = x at returns
    rw [iterate_succ_apply'] at returns
    rw [← returns]
    exact small _

private theorem settled (x : ℕ) : toggle^[1] x ∈ periodicPts toggle := by
  change toggle x ∈ periodicPts toggle
  have hz : 0 ∈ periodicPts toggle := mem_periodicPts.mpr ⟨2, by decide, rfl⟩
  have ho : 1 ∈ periodicPts toggle := mem_periodicPts.mpr ⟨2, by decide, rfl⟩
  cases x with
  | zero => exact ho
  | succ x => cases x <;> exact hz

-- A single iterate retracts onto the cycle even though the carrier is infinite.
example : ∃ p : ℕ, 1 ≤ p ∧ 0 < p ∧ (∀ x, toggle^[p] (toggle^[p] x) = toggle^[p] x) ∧
    Set.range (toggle^[p]) = periodicPts toggle :=
  exists_idempotent_iterate_of_finitePeriodicCover toggle {0, 1} covers 1 settled

-- Entry into the cycle does not imply idempotence at that entry depth.
example : toggle^[1] (toggle^[1] 0) ≠ toggle^[1] 0 := by decide

example : Set.range (toggle^[2]) = periodicPts toggle := by
  apply range_iterate_eq_periodicPts_of_idempotent toggle (by decide)
  intro x
  cases x with
  | zero => rfl
  | succ x => cases x <;> rfl
