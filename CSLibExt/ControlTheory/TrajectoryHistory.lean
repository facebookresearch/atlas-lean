/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Finite histories of discrete-time trajectories

A depth-`d` register holds the current state at slot zero and the previous `d` states
in increasing order of age. The states before time zero are supplied as initial data.
At time `n`, a slot of age `i ≤ n` reads the original run at `n - i`; for `n ≤ i` it
reads initial slot `i - n`. The two descriptions agree when `n = i`.
-/

@[expose] public section

namespace ControlTheory

variable {X U O : Type*} {d : ℕ}

/-- Apply the original update to slot zero and shift the old states toward greater ages. -/
def historySystem (S : Cslib.FLTS X U) (d : ℕ) : Cslib.FLTS (Fin (d + 1) → X) U :=
  ⟨fun h u => Fin.cases (S.tr (h 0) u) (fun i => h i.castSucc)⟩

@[simp] theorem historySystem_tr_zero (S : Cslib.FLTS X U) (h : Fin (d + 1) → X) (u : U) :
    (historySystem S d).tr h u 0 = S.tr (h 0) u := rfl

@[simp] theorem historySystem_tr_succ (S : Cslib.FLTS X U) (h : Fin (d + 1) → X) (u : U)
    (i : Fin d) : (historySystem S d).tr h u i.succ = h i.castSucc := rfl

/-- Reading slot zero recovers the original trajectory, regardless of the older initial slots. -/
theorem trajectory_history_zero (S : Cslib.FLTS X U) (initial : Fin (d + 1) → X)
    (input : ℕ → U) (n : ℕ) :
    trajectory (historySystem S d) initial input n 0 = trajectory S (initial 0) input n := by
  induction n with
  | zero => rw [trajectory_zero, trajectory_zero]
  | succ n ih => rw [trajectory_succ, historySystem_tr_zero, trajectory_succ, ih]

/-- After `i` steps of delay, slot `i` reads the state of the original run. -/
theorem trajectory_history_add_age (S : Cslib.FLTS X U) (initial : Fin (d + 1) → X)
    (input : ℕ → U) (n : ℕ) (i : Fin (d + 1)) :
    trajectory (historySystem S d) initial input (n + i.val) i =
      trajectory S (initial 0) input n := by
  have atAge (k : ℕ) : ∀ i : Fin (d + 1), i.val = k →
      trajectory (historySystem S d) initial input (n + i.val) i =
        trajectory S (initial 0) input n := by
    induction k with
    | zero =>
      intro i hi
      have hz : i = 0 := Fin.ext hi
      subst i
      exact trajectory_history_zero S initial input n
    | succ k ih =>
      intro i
      refine Fin.cases ?_ ?_ i
      · intro hi
        exact (Nat.noConfusion hi)
      · intro j hj
        simp only [Fin.val_succ, Nat.add_succ]
        rw [trajectory_succ (historySystem S d), historySystem_tr_succ]
        exact ih j.castSucc (Nat.succ.inj hj)
  exact atAge i.val i rfl

/-- Before a slot has been filled from the run, it reads the corresponding older slot
of the supplied initial register. At equality it reads initial slot zero. -/
theorem trajectory_history_initial (S : Cslib.FLTS X U) (initial : Fin (d + 1) → X)
    (input : ℕ → U) (n : ℕ) (i : Fin (d + 1)) (hi : n ≤ i.val) :
    trajectory (historySystem S d) initial input n i =
      initial ⟨i.val - n, (Nat.sub_le _ _).trans_lt i.isLt⟩ := by
  induction n generalizing i with
  | zero =>
    rw [trajectory_zero]
    rfl
  | succ n ih =>
    revert hi
    refine Fin.cases ?_ ?_ i
    · intro hi
      change n + 1 ≤ 0 at hi
      omega
    · intro j hj
      rw [trajectory_succ, historySystem_tr_succ]
      simpa only [Fin.val_succ, Fin.val_castSucc, Nat.succ_sub_succ_eq_sub] using
        ih j.castSucc (Nat.le_of_succ_le_succ hj)

/-- If the age does not exceed the elapsed time, the slot selects that earlier run state. -/
theorem trajectory_history_of_age_le (S : Cslib.FLTS X U) (initial : Fin (d + 1) → X)
    (input : ℕ → U) (n : ℕ) (i : Fin (d + 1)) (hi : i.val ≤ n) :
    trajectory (historySystem S d) initial input n i =
      trajectory S (initial 0) input (n - i.val) := by
  have h := trajectory_history_add_age S initial input (n - i.val) i
  rwa [Nat.sub_add_cancel hi] at h

/-- Reading an age slot with an observation map delays the original observations by that age. -/
theorem observations_history_delay (S : Cslib.FLTS X U) (observe : X → O)
    (initial : Fin (d + 1) → X) (input : ℕ → U) (i : Fin (d + 1)) (n : ℕ) :
    observations (historySystem S d) (fun h => observe (h i)) initial input (n + i.val) =
      observations S observe (initial 0) input n := by
  rw [observations_apply, observations_apply]
  exact congrArg observe (trajectory_history_add_age S initial input n i)

end ControlTheory
