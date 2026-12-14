/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.InvariantSubsystem

open ControlTheory

private def growOrReset : Cslib.FLTS ℕ Bool := ⟨fun x u => if u then x + 1 else 0⟩
private def positive : Set ℕ := {x | 0 < x}
private def growOnly : Set Bool := {true}

private theorem staysPositive (x : positive) (u : growOnly) :
    growOrReset.tr x.val u.val ∈ positive := by
  have h : u.val = true := Set.mem_singleton_iff.mp u.property
  change 0 < (if u.val then x.val + 1 else 0)
  simp [h]

private def start : positive := ⟨1, Nat.zero_lt_succ 0⟩
private def finish : positive := ⟨3, Nat.zero_lt_succ 2⟩

-- A two-step ambient witness with permitted inputs lifts to an exact subtype endpoint.
example : ∃ input : ℕ → growOnly,
    trajectory (invariantSubsystem growOrReset positive growOnly staysPositive) start input 2 =
      finish := by
  apply (exists_trajectory_invariantSubsystem_eq_iff staysPositive start finish 2).mpr
  refine ⟨fun _ => true, fun _ => Set.mem_singleton_iff.mpr rfl, ?_⟩
  simp only [trajectory_succ, trajectory_zero]
  rfl

-- The restriction does not assert that the excluded reset input preserves the region.
example : growOrReset.tr start.val false ∉ positive := by
  change ¬ 0 < 0
  exact Nat.lt_irrefl 0

example (input : ℕ → growOnly) :
    observations (invariantSubsystem growOrReset positive growOnly staysPositive)
      (fun y => y.val) start input = observations growOrReset id 1 (fun k => (input k).val) :=
  observations_invariantSubsystem staysPositive id start input
