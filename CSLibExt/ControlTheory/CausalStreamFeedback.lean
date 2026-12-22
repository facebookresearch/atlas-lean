/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Logic.Function.Iterate

/-!
# Feedback on strictly causal streams

A strictly causal operator determines its output at time `n` from inputs strictly before
`n`. Each iteration then settles one more entry independently of the starting stream.
The diagonal of the iterates gives the unique fixed stream. For a discrete-time system
observed before each update, this solves the equation that feeds outputs back as inputs.
-/

@[expose] public section

namespace ControlTheory

variable {A B X U : Type*}

/-- The output at time `n` depends only on input entries with indices strictly less than `n`. -/
def StrictlyCausal (F : (ℕ → A) → (ℕ → B)) : Prop :=
  ∀ (n : ℕ) (s t : ℕ → A), (∀ j < n, s j = t j) → F s n = F t n

/-- Once enough iterations have taken place, the first `k` output entries agree even
if the iteration counts and starting streams differ. -/
theorem StrictlyCausal.iterates_agree_before {F : (ℕ → A) → (ℕ → A)}
    (hF : StrictlyCausal F) (s t : ℕ → A) (k a b : ℕ) (ha : k ≤ a) (hb : k ≤ b) :
    ∀ n < k, (F^[a] s) n = (F^[b] t) n := by
  induction k generalizing a b with
  | zero => exact fun n hn => (Nat.not_lt_zero n hn).elim
  | succ k ih =>
    obtain _ | a := a
    · omega
    obtain _ | b := b
    · omega
    intro n hn
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hF n _ _ (fun j hj => ih a b (by omega) (by omega) j (by omega))

/-- The entry at time `n` is taken after the first `n + 1` iterations. -/
def diagonalStream (F : (ℕ → A) → (ℕ → A)) (seed : ℕ → A) : ℕ → A :=
  fun n => (F^[n + 1] seed) n

/-- For a strictly causal operator, the diagonal stream solves the feedback equation. -/
theorem StrictlyCausal.diagonal_fixed {F : (ℕ → A) → (ℕ → A)}
    (hF : StrictlyCausal F) (seed : ℕ → A) : F (diagonalStream F seed) = diagonalStream F seed := by
  funext n
  calc
    F (diagonalStream F seed) n = F (F^[n] seed) n := by
      apply hF
      intro j hj
      exact hF.iterates_agree_before seed seed (j + 1) (j + 1) n le_rfl (by omega)
        j (Nat.lt_succ_self j)
    _ = diagonalStream F seed n := by rw [diagonalStream, Function.iterate_succ_apply']

/-- Any two solutions of a strictly causal feedback equation coincide. -/
theorem StrictlyCausal.fixed_unique {F : (ℕ → A) → (ℕ → A)} (hF : StrictlyCausal F)
    {s t : ℕ → A} (hs : F s = s) (ht : F t = t) : s = t := by
  have agreeBefore (k : ℕ) : ∀ n < k, s n = t n := by
    induction k with
    | zero => exact fun n hn => (Nat.not_lt_zero n hn).elim
    | succ k ih =>
      intro n hn
      have he := hF n s t (fun j hj => ih j (by omega))
      rwa [hs, ht] at he
  exact funext fun n => agreeBefore (n + 1) n (Nat.lt_succ_self n)

/-- A seed stream ensures existence, but the unique solution does not depend on the seed. -/
theorem StrictlyCausal.existsUnique_fixed {F : (ℕ → A) → (ℕ → A)}
    (hF : StrictlyCausal F) (seed : ℕ → A) : ∃! s, F s = s :=
  ⟨diagonalStream F seed, hF.diagonal_fixed seed, fun _ hs =>
    hF.fixed_unique hs (hF.diagonal_fixed seed)⟩

/-- Observations of the current state are strictly causal as functions of the input stream. -/
theorem observations_strictlyCausal (S : Cslib.FLTS X U) (observe : X → B) (x : X) :
    StrictlyCausal (observations S observe x) := by
  intro n s t h
  have states (k : ℕ) (hk : k ≤ n) : trajectory S x s k = trajectory S x t k := by
    induction k with
    | zero => rw [trajectory_zero, trajectory_zero]
    | succ k ih =>
      rw [trajectory_succ, trajectory_succ, ih (by omega), h k (by omega)]
  rw [observations_apply, observations_apply, states n le_rfl]

/-- Feeding the current observation back as the next transition input has a unique solution.
The initial state supplies a seed input value, so no separate inhabitedness assumption is needed. -/
theorem existsUnique_observationFeedback (S : Cslib.FLTS X U) (observe : X → U) (x : X) :
    ∃! input, observations S observe x input = input :=
  (observations_strictlyCausal S observe x).existsUnique_fixed (fun _ => observe x)

/-- The state stream of a feedback solution follows the autonomous closed-loop update. -/
theorem trajectory_eq_closedLoop (S : Cslib.FLTS X U) (observe : X → U) (x : X)
    {input : ℕ → U} (h : observations S observe x input = input) :
    trajectory S x input = trajectory (autonomous fun y => S.tr y (observe y)) x (fun _ => ()) := by
  apply eq_trajectory_of_recurrence
  · exact trajectory_zero S x input
  · intro n
    have hn := congrFun h n
    rw [observations_apply] at hn
    rw [trajectory_succ, autonomous_tr, hn]

end ControlTheory
