/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Finite phase clocks for periodic updates

An update that repeats after `p > 0` ticks can store time modulo `p` alongside its state.
The update reads the current phase and advances it by one. Starting at any absolute time,
the augmented run follows exactly the original time-dependent update on the same input
stream. Only the clock is finite; the plant state need not be finite or periodic.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- The phase of absolute time `t` for a positive period. -/
def phaseAt (p : ℕ) (hp : 0 < p) (t : ℕ) : Fin p := ⟨t % p, Nat.mod_lt _ hp⟩

/-- Advancing the finite phase gives the phase of the next absolute time. -/
theorem phaseAt_succ (p : ℕ) (hp : 0 < p) (t : ℕ) :
    phaseAt p hp ((phaseAt p hp t).val + 1) = phaseAt p hp (t + 1) := by
  apply Fin.ext
  change (t % p + 1) % p = (t + 1) % p
  calc
    (t % p + 1) % p = ((t % p) % p + 1 % p) % p := Nat.add_mod _ _ _
    _ = (t + 1) % p := by rw [Nat.mod_mod, ← Nat.add_mod]

/-- A periodic update is determined by its values on the finite phases. -/
theorem periodicUpdate_eq_phase (step : ℕ → X → U → X) (p : ℕ) (hp : 0 < p)
    (periodic : ∀ t, step (t + p) = step t) (t : ℕ) :
    step t = step (phaseAt p hp t).val := by
  have repeats (r q : ℕ) : step (r + p * q) = step r := by
    induction q with
    | zero => simp only [Nat.mul_zero, Nat.add_zero]
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, periodic, ih]
  exact (congrArg step (Nat.mod_add_div t p).symm).trans (repeats (t % p) (t / p))

/-- A time-homogeneous system with a finite phase clock. The plant uses the old phase. -/
def phaseClockSystem (p : ℕ) (hp : 0 < p) (step : Fin p → X → U → X) :
    Cslib.FLTS (Fin p × X) U :=
  ⟨fun s u => (phaseAt p hp (s.1.val + 1), step s.1 s.2 u)⟩

/-- The clock component tracks absolute time modulo the period at every step. -/
theorem phaseClock_trajectory_phase (p : ℕ) (hp : 0 < p) (step : Fin p → X → U → X)
    (start : ℕ) (x₀ : X) (input : ℕ → U) (n : ℕ) :
    (trajectory (phaseClockSystem p hp step) (phaseAt p hp start, x₀) input n).1 =
      phaseAt p hp (start + n) := by
  induction n with
  | zero => simp only [trajectory_zero, Nat.add_zero]
  | succ n ih =>
    rw [trajectory_succ]
    change phaseAt p hp
        ((trajectory (phaseClockSystem p hp step) (phaseAt p hp start, x₀) input n).1.val + 1) =
      phaseAt p hp (start + (n + 1))
    rw [ih, phaseAt_succ, Nat.add_assoc]

/-- A run of the absolute-time recurrence is exactly the plant component of the finite-clock
trajectory, with the same start and input stream. -/
theorem periodicPhaseClock_trajectory_iff (step : ℕ → X → U → X) (p : ℕ) (hp : 0 < p)
    (periodic : ∀ t, step (t + p) = step t) (start : ℕ) (x₀ : X) (input : ℕ → U)
    (run : ℕ → X) :
    (run 0 = x₀ ∧ ∀ n, run (n + 1) = step (start + n) (run n) (input n)) ↔
      run = fun n => (trajectory (phaseClockSystem p hp (fun k => step k.val))
        (phaseAt p hp start, x₀) input n).2 := by
  let C := phaseClockSystem p hp (fun k => step k.val)
  let T := trajectory C (phaseAt p hp start, x₀) input
  change (run 0 = x₀ ∧ ∀ n, run (n + 1) = step (start + n) (run n) (input n)) ↔
    run = fun n => (T n).2
  constructor
  · rintro ⟨initial, advance⟩
    have lifted : (fun n => (phaseAt p hp (start + n), run n)) = T := by
      apply eq_trajectory_of_recurrence
      · rw [Nat.add_zero, initial]
      · intro n
        change (phaseAt p hp (start + (n + 1)), run (n + 1)) =
          (phaseAt p hp ((phaseAt p hp (start + n)).val + 1),
            step (phaseAt p hp (start + n)).val (run n) (input n))
        rw [phaseAt_succ, Nat.add_assoc, advance,
          periodicUpdate_eq_phase step p hp periodic (start + n)]
    funext n
    exact congrArg Prod.snd (congrFun lifted n)
  · rintro rfl
    refine ⟨congrArg Prod.snd (trajectory_zero C (phaseAt p hp start, x₀) input), ?_⟩
    intro n
    have clock : (T n).1 = phaseAt p hp (start + n) :=
      phaseClock_trajectory_phase p hp (fun k => step k.val) start x₀ input n
    have next : (T (n + 1)).2 = step (T n).1.val (T n).2 (input n) :=
      congrArg Prod.snd (trajectory_succ C (phaseAt p hp start, x₀) input n)
    change (T (n + 1)).2 = step (start + n) (T n).2 (input n)
    rw [next, clock, ← periodicUpdate_eq_phase step p hp periodic (start + n)]

end ControlTheory
