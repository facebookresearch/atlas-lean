/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Two-sided trajectories with reversible updates

If each input selects an equivalence of the state space, a total integer-indexed input
stream and the state at time zero determine the entire run. At time `t < 0`, compute the
predecessor by undoing the update selected by input `t`, not input `t + 1`.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- Forget the inverses and use the equivalences as ordinary forward updates. -/
def reversibleSystem (step : U → X ≃ X) : Cslib.FLTS X U := ⟨fun x u => step u x⟩

/-- At depth `n` in the past, the state is the state at time `-n`. -/
def reverseStates (step : U → X ≃ X) (x₀ : X) (input : Int → U) : ℕ → X
  | 0 => x₀
  | n + 1 => (step (input (Int.negSucc n))).symm (reverseStates step x₀ input n)

/-- The ordinary trajectory at nonnegative times, extended by inverse steps at negative times. -/
def twoSidedTrajectory (step : U → X ≃ X) (x₀ : X) (input : Int → U) : Int → X
  | .ofNat n => trajectory (reversibleSystem step) x₀ (fun k => input (Int.ofNat k)) n
  | .negSucc n => reverseStates step x₀ input (n + 1)

/-- Restricting to nonnegative times recovers the existing forward trajectory. -/
theorem twoSidedTrajectory_ofNat (step : U → X ≃ X) (x₀ : X) (input : Int → U) (n : ℕ) :
    twoSidedTrajectory step x₀ input (Int.ofNat n) =
      trajectory (reversibleSystem step) x₀ (fun k => input (Int.ofNat k)) n := rfl

/-- The shared starting state is at integer time zero. -/
theorem twoSidedTrajectory_zero (step : U → X ≃ X) (x₀ : X) (input : Int → U) :
    twoSidedTrajectory step x₀ input 0 = x₀ := by
  change trajectory (reversibleSystem step) x₀ (fun k => input (Int.ofNat k)) 0 = x₀
  exact trajectory_zero _ _ _

/-- The forward update holds at every integer, including the step from `-1` to `0`. -/
theorem twoSidedTrajectory_succ (step : U → X ≃ X) (x₀ : X) (input : Int → U) (t : Int) :
    twoSidedTrajectory step x₀ input (t + 1) =
      step (input t) (twoSidedTrajectory step x₀ input t) := by
  cases t with
  | ofNat n =>
    exact trajectory_succ (reversibleSystem step) x₀ (fun k => input (Int.ofNat k)) n
  | negSucc n =>
    cases n with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 from rfl, twoSidedTrajectory_zero]
      exact ((step (input (Int.negSucc 0))).apply_symm_apply x₀).symm
    | succ n =>
      change reverseStates step x₀ input (n + 1) =
        step (input (Int.negSucc (n + 1)))
          ((step (input (Int.negSucc (n + 1)))).symm (reverseStates step x₀ input (n + 1)))
      exact ((step (input (Int.negSucc (n + 1)))).apply_symm_apply _).symm

/-- The time-zero state and the update law uniquely characterize the two-sided trajectory. -/
theorem twoSidedTrajectory_iff (step : U → X ≃ X) (x₀ : X) (input : Int → U)
    (run : Int → X) :
    (run 0 = x₀ ∧ ∀ t : Int, run (t + 1) = step (input t) (run t)) ↔
      run = twoSidedTrajectory step x₀ input := by
  constructor
  · rintro ⟨h₀, next⟩
    have forward (n : ℕ) : run (Int.ofNat n) = twoSidedTrajectory step x₀ input (Int.ofNat n) := by
      induction n with
      | zero => exact h₀.trans (twoSidedTrajectory_zero step x₀ input).symm
      | succ n ih =>
        change run (Int.ofNat n + 1) = twoSidedTrajectory step x₀ input (Int.ofNat n + 1)
        rw [next, twoSidedTrajectory_succ, ih]
    have backward (n : ℕ) :
        run (Int.negSucc n) = twoSidedTrajectory step x₀ input (Int.negSucc n) := by
      induction n with
      | zero =>
        apply (step (input (Int.negSucc 0))).injective
        rw [← next (Int.negSucc 0), ← twoSidedTrajectory_succ]
        exact forward 0
      | succ n ih =>
        apply (step (input (Int.negSucc (n + 1)))).injective
        rw [← next (Int.negSucc (n + 1)), ← twoSidedTrajectory_succ]
        exact ih
    funext t
    cases t with
    | ofNat n => exact forward n
    | negSucc n => exact backward n
  · rintro rfl
    exact ⟨twoSidedTrajectory_zero step x₀ input, twoSidedTrajectory_succ step x₀ input⟩

end ControlTheory
