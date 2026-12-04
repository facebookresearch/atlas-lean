/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem358IntervalSums
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

open MathlibExt.NumberTheory.ErdosProblem358IntervalSumsWanted
open scoped BigOperators

example : conjecture := conjecture_holds

/-- The zero-based sequence `1, 2, 3, …` represents `3` as both `1+2` and `3`. -/
example : RepCount (fun i ↦ i + 1) 3 = 2 := by
  let s : Finset (ℕ × ℕ) := {(0, 1), (2, 2)}
  change Nat.card {p : ℕ × ℕ // p.1 ≤ p.2 ∧ (∑ i ∈ Finset.Icc p.1 p.2, (i + 1)) = 3} = 2
  apply (Nat.subtype_card s ?_).trans (by decide)
  rintro ⟨u, v⟩
  change (u, v) ∈ s ↔ u ≤ v ∧ (∑ i ∈ Finset.Icc u v, (i + 1)) = 3
  constructor
  · intro h
    simp [s] at h
    rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := h <;> decide
  · rintro ⟨h, hsum⟩
    have hv : v + 1 ≤ ∑ i ∈ Finset.Icc u v, (i + 1) :=
      Finset.single_le_sum (f := fun i ↦ i + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨h, le_rfl⟩)
    rw [hsum] at hv
    have hv' : v ≤ 2 := by omega
    have hu' : u ≤ 2 := by omega
    interval_cases u <;> interval_cases v <;> (revert h hsum; decide)

/-- A one-term sum is counted and uses the same index at both endpoints. -/
example : RepCount (fun i ↦ i + 1) 1 = 1 := by
  let s : Finset (ℕ × ℕ) := {(0, 0)}
  change Nat.card {p : ℕ × ℕ // p.1 ≤ p.2 ∧ (∑ i ∈ Finset.Icc p.1 p.2, (i + 1)) = 1} = 1
  apply (Nat.subtype_card s ?_).trans (by decide)
  rintro ⟨u, v⟩
  change (u, v) ∈ s ↔ u ≤ v ∧ (∑ i ∈ Finset.Icc u v, (i + 1)) = 1
  constructor
  · intro h
    simp [s] at h
    obtain ⟨rfl, rfl⟩ := h
    decide
  · rintro ⟨h, hsum⟩
    have hv : v + 1 ≤ ∑ i ∈ Finset.Icc u v, (i + 1) :=
      Finset.single_le_sum (f := fun i ↦ i + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.mpr ⟨h, le_rfl⟩)
    rw [hsum] at hv
    have hv' : v = 0 := by omega
    have hu' : u = 0 := by omega
    simp [s, hv', hu']
