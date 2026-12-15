/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Order.FixedPoints

/-!
# Time-dependent safety feedback

The safety kernel consists of pairs of an absolute time and a state. Its predecessor
requires safety now and a permitted input leading to the kernel at the next time.
A single time-and-state feedback map can realize safety from every pair in the kernel.
Neither the state nor the input type needs to be finite.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- Keep safe pairs with a permitted transition to the proposed continuation predicate. -/
def timedSafetyPredecessor (S : Cslib.FLTS X U) (safe : ℕ → X → Prop)
    (permit : ℕ → X → U → Prop) : (ℕ → X → Prop) →o (ℕ → X → Prop) where
  toFun P t x := safe t x ∧ ∃ u, permit t x u ∧ P (t + 1) (S.tr x u)
  monotone' := by
    rintro P Q h t x ⟨here, u, allowed, next⟩
    exact ⟨here, u, allowed, h (t + 1) (S.tr x u) next⟩

/-- The largest predicate closed under a permitted continuation inside the safe states. -/
def timedSafetyKernel (S : Cslib.FLTS X U) (safe : ℕ → X → Prop)
    (permit : ℕ → X → U → Prop) : ℕ → X → Prop := (timedSafetyPredecessor S safe permit).gfp

/-- The kernel unfolds into a check now and one permitted step into the next-time kernel. -/
theorem timedSafetyKernel_iff_step (S : Cslib.FLTS X U) (safe : ℕ → X → Prop)
    (permit : ℕ → X → U → Prop) (t : ℕ) (x : X) :
    timedSafetyKernel S safe permit t x ↔
      safe t x ∧ ∃ u, permit t x u ∧ timedSafetyKernel S safe permit (t + 1) (S.tr x u) := by
  have fixed : timedSafetyPredecessor S safe permit (timedSafetyKernel S safe permit) =
      timedSafetyKernel S safe permit := (timedSafetyPredecessor S safe permit).map_gfp
  exact Iff.of_eq (congrFun (congrFun fixed t) x).symm

/-- At local step `n`, select the input using absolute time `t + n` and the current state. -/
def timedFeedbackRun (S : Cslib.FLTS X U) (action : ℕ → X → U) (t : ℕ) (x : X) : ℕ → X
  | 0 => x
  | n + 1 =>
    let y := timedFeedbackRun S action t x n
    S.tr y (action (t + n) y)

/-- One feedback map works for every viable time and state. The fallback is used only to
make the map total off the kernel; no property is claimed there. -/
theorem exists_timedSafetyFeedback (S : Cslib.FLTS X U) (safe : ℕ → X → Prop)
    (permit : ℕ → X → U → Prop) (fallback : U) :
    ∃ action : ℕ → X → U, ∀ t x, timedSafetyKernel S safe permit t x → ∀ n,
      let y := timedFeedbackRun S action t x n
      safe (t + n) y ∧ permit (t + n) y (action (t + n) y) := by
  classical
  let K := timedSafetyKernel S safe permit
  let action (s : ℕ) (y : X) : U :=
    if h : K s y then Classical.choose ((timedSafetyKernel_iff_step S safe permit s y).mp h).2
    else fallback
  have chosen (s : ℕ) (y : X) (h : K s y) :
      permit s y (action s y) ∧ K (s + 1) (S.tr y (action s y)) := by
    simpa [action, h] using
      Classical.choose_spec ((timedSafetyKernel_iff_step S safe permit s y).mp h).2
  refine ⟨action, fun t x start n => ?_⟩
  have stays (j : ℕ) : K (t + j) (timedFeedbackRun S action t x j) := by
    induction j with
    | zero =>
      change K t x
      exact start
    | succ j ih =>
      rw [← Nat.add_assoc]
      exact (chosen (t + j) _ ih).2
  exact ⟨((timedSafetyKernel_iff_step S safe permit _ _).mp (stays n)).1,
    (chosen (t + n) _ (stays n)).1⟩

/-- Kernel membership is equivalent to an infinite safe run with a permitted input
at every step. The equivalence needs no global fallback or nonempty-input assumption. -/
theorem timedSafetyKernel_iff_exists_run (S : Cslib.FLTS X U) (safe : ℕ → X → Prop)
    (permit : ℕ → X → U → Prop) (t : ℕ) (x : X) :
    timedSafetyKernel S safe permit t x ↔ ∃ input : ℕ → U, ∀ n,
      safe (t + n) (trajectory S x input n) ∧
        permit (t + n) (trajectory S x input n) (input n) := by
  constructor
  · intro h
    obtain ⟨_, fallback, _, _⟩ := (timedSafetyKernel_iff_step S safe permit t x).mp h
    obtain ⟨action, works⟩ := exists_timedSafetyFeedback S safe permit fallback
    let run := timedFeedbackRun S action t x
    let input (n : ℕ) := action (t + n) (run n)
    have same : run = trajectory S x input :=
      eq_trajectory_of_recurrence S x input rfl (fun _ => rfl)
    refine ⟨input, fun n => ?_⟩
    change safe (t + n) (trajectory S x input n) ∧
      permit (t + n) (trajectory S x input n) (action (t + n) (run n))
    rw [← same]
    exact works t x h n
  · rintro ⟨input, good⟩
    let P (s : ℕ) (y : X) := ∃ n, t + n = s ∧ trajectory S x input n = y
    have closed : P ≤ timedSafetyPredecessor S safe permit P := by
      rintro s y ⟨n, rfl, rfl⟩
      exact ⟨(good n).1, input n, (good n).2,
        n + 1, (Nat.add_assoc t n 1).symm, trajectory_succ S x input n⟩
    exact (timedSafetyPredecessor S safe permit).le_gfp closed t x
      ⟨0, Nat.add_zero t, trajectory_zero S x input⟩

end ControlTheory
