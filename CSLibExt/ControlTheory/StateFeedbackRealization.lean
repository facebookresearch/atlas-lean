/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# State-feedback realization of a prescribed trajectory

A fixed input-driven run admits state-only feedback precisely when visits to the same state
agree on the required successor. The feedback can select the input from any one visit.
Replaying the original input stream itself requires a stronger condition: the input, not
just its effect on the state, must agree at all visits to the same state.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

private noncomputable def chooseVisitInput (run : ℕ → X) (input : ℕ → U) (x : X) : U := by
  classical
  exact if h : ∃ n, run n = x then input (Classical.choose h) else input 0

private theorem chooseVisitInput_at (run : ℕ → X) (input : ℕ → U) (n : ℕ) :
    ∃ k, run k = run n ∧ chooseVisitInput run input (run n) = input k := by
  classical
  have hit : ∃ k, run k = run n := ⟨n, rfl⟩
  exact ⟨Classical.choose hit, Classical.choose_spec hit, by simp [chooseVisitInput, hit]⟩

/-- An action map can replay the original inputs from the visited states exactly when
all visits to the same state request the same input. -/
theorem exists_stateFeedback_replays_iff (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) :
    (∃ action : X → U, ∀ n, action (trajectory S x₀ input n) = input n) ↔
      ∀ i j, trajectory S x₀ input i = trajectory S x₀ input j → input i = input j := by
  constructor
  · rintro ⟨action, follows⟩ i j equal
    exact (follows i).symm.trans ((congrArg action equal).trans (follows j))
  · intro consistent
    refine ⟨chooseVisitInput (trajectory S x₀ input) input, fun n => ?_⟩
    obtain ⟨k, position, chosen⟩ := chooseVisitInput_at (trajectory S x₀ input) input n
    exact chosen.trans (consistent k n position)

/-- A time-independent action map reproduces the state run if and only if revisiting a
state never requires a different successor. The inputs at those visits may differ. -/
theorem exists_stateFeedback_trajectory_iff (S : Cslib.FLTS X U) (x₀ : X) (input : ℕ → U) :
    (∃ action : X → U,
      trajectory (autonomous (fun x => S.tr x (action x))) x₀ (fun _ => ()) =
        trajectory S x₀ input) ↔
      ∀ i j, trajectory S x₀ input i = trajectory S x₀ input j →
        trajectory S x₀ input (i + 1) = trajectory S x₀ input (j + 1) := by
  let run := trajectory S x₀ input
  change (∃ action : X → U,
    trajectory (autonomous (fun x => S.tr x (action x))) x₀ (fun _ => ()) = run) ↔
      ∀ i j, run i = run j → run (i + 1) = run (j + 1)
  constructor
  · rintro ⟨action, realizes⟩ i j same
    have step (n : ℕ) : run (n + 1) = S.tr (run n) (action (run n)) := by
      have h := trajectory_succ (autonomous (fun x => S.tr x (action x))) x₀ (fun _ => ()) n
      rwa [autonomous_tr, realizes] at h
    rw [step i, step j, same]
  · intro consistent
    let action := chooseVisitInput run input
    have follows (n : ℕ) : run (n + 1) = S.tr (run n) (action (run n)) := by
      obtain ⟨k, position, chosen⟩ := chooseVisitInput_at run input n
      change action (run n) = input k at chosen
      calc
        run (n + 1) = run (k + 1) := (consistent k n position).symm
        _ = S.tr (run k) (input k) := trajectory_succ S x₀ input k
        _ = S.tr (run n) (action (run n)) := by rw [position, chosen]
    refine ⟨action, Eq.symm ?_⟩
    apply eq_trajectory_of_recurrence
    · exact trajectory_zero S x₀ input
    · intro n
      rw [autonomous_tr]
      exact follows n

end ControlTheory
