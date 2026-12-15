/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.DisturbanceSafety

namespace ControlTheory

private def absorbingFailure : Cslib.FLTS Bool (Bool × Bool) :=
  ⟨fun failed p ↦ failed || (p.1 && p.2)⟩

example : false ∈ robustSafetyKernel absorbingFailure (· = false) (fun _ u ↦ u = false) := by
  have hK : RobustInvariant absorbingFailure (· = false) (fun _ u ↦ u = false) {false} := by
    intro x hx
    have e : x = false := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨rfl, false, rfl, fun w ↦ by simp [absorbingFailure]⟩
  exact subset_robustSafetyKernel hK (Set.mem_singleton false)

private def guess : Cslib.FLTS Bool (Bool × Bool) :=
  ⟨fun _ p ↦ p.1 != p.2⟩

-- For each disturbance there is a matching input, but no single input works first.
example : false ∉ robustSafetyKernel guess (· = false) (fun _ _ ↦ True) := by
  intro hk
  obtain ⟨_, u, _, hu⟩ := (mem_robustSafetyKernel_iff guess (· = false) (fun _ _ ↦ True) false).mp hk
  have hs := (robustSafetyKernel_invariant guess (· = false) (fun _ _ ↦ True) (hu (!u))).1
  cases u <;> simp [guess] at hs

private def lastDisturbance : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, history => history ⟨n, Nat.lt_succ_self n⟩

private def storeDisturbance : Cslib.FLTS Bool (Bool × Bool) :=
  ⟨fun _ p ↦ p.2⟩

-- The state stores the previous disturbance, so the lagged policy satisfies
-- the permission rule that the input equal the current state.
example : false ∈ robustSafetyKernel storeDisturbance (fun _ ↦ True) Eq := by
  apply mem_robustSafetyKernel_of_historyPolicy storeDisturbance (fun _ ↦ True) Eq false false
    lastDisturbance
  intro d n
  refine ⟨trivial, ?_⟩
  cases n with
  | zero => simp [lastDisturbance]
  | succ n =>
    rw [disturbanceHistoryRun_succ]
    rfl

end ControlTheory
