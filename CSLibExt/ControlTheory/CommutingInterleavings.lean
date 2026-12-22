/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Interleaving commuting updates on a shared state

Two input streams can update the same state under a schedule that consumes the next input
from one stream at each step. If every left update commutes with every right update, the
state after any finite prefix is obtained by first running its left steps, then its right
steps. Input order within each stream is preserved; no commutativity within a stream is needed.
-/

@[expose] public section

namespace ControlTheory

variable {X U V : Type*}

/-- Combine two update families on the same state by tagging their inputs. -/
def interleavedSystem (L : Cslib.FLTS X U) (R : Cslib.FLTS X V) : Cslib.FLTS X (U ⊕ V) :=
  ⟨fun x input => Sum.elim (L.tr x) (R.tr x) input⟩

/-- Count left (`false`) and right (`true`) steps strictly before the specified time. -/
def interleavingCounts (chooseRight : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let counts := interleavingCounts chooseRight n
    match chooseRight n with
    | false => (counts.1 + 1, counts.2)
    | true => (counts.1, counts.2 + 1)

/-- At each step use the next input from the chosen stream. -/
def interleavedInputs (chooseRight : ℕ → Bool) (left : ℕ → U) (right : ℕ → V)
    (n : ℕ) : U ⊕ V :=
  match chooseRight n with
  | false => .inl (left (interleavingCounts chooseRight n).1)
  | true => .inr (right (interleavingCounts chooseRight n).2)

/-- Each scheduled step consumes exactly one input. -/
theorem interleavingCounts_sum (chooseRight : ℕ → Bool) (n : ℕ) :
    (interleavingCounts chooseRight n).1 + (interleavingCounts chooseRight n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : chooseRight n <;> simp only [interleavingCounts, h, Nat.add_succ, Nat.succ_add, ih]

private theorem trajectory_right_after_left_step (L : Cslib.FLTS X U) (R : Cslib.FLTS X V)
    (commute : ∀ x u v, L.tr (R.tr x v) u = R.tr (L.tr x u) v)
    (x : X) (u : U) (right : ℕ → V) (n : ℕ) :
    trajectory R (L.tr x u) right n = L.tr (trajectory R x right n) u := by
  induction n with
  | zero => rw [trajectory_zero, trajectory_zero]
  | succ n ih => rw [trajectory_succ, trajectory_succ, ih, commute]

/-- Under cross-family commutation, a scheduled run can be normalized to its left prefix
followed by its right prefix, with no reordering within either prefix. -/
theorem trajectory_interleavedInputs (L : Cslib.FLTS X U) (R : Cslib.FLTS X V)
    (commute : ∀ x u v, L.tr (R.tr x v) u = R.tr (L.tr x u) v)
    (x : X) (left : ℕ → U) (right : ℕ → V) (chooseRight : ℕ → Bool) (n : ℕ) :
    trajectory (interleavedSystem L R) x (interleavedInputs chooseRight left right) n =
      trajectory R (trajectory L x left (interleavingCounts chooseRight n).1) right
        (interleavingCounts chooseRight n).2 := by
  induction n with
  | zero => simp only [interleavingCounts, trajectory_zero]
  | succ n ih =>
    rw [trajectory_succ, ih]
    cases h : chooseRight n
    · simp only [interleavedInputs, interleavingCounts, h, interleavedSystem, Sum.elim_inl,
        trajectory_succ L]
      exact (trajectory_right_after_left_step L R commute _ _ right _).symm
    · simp only [interleavedInputs, interleavingCounts, h, interleavedSystem, Sum.elim_inr,
        trajectory_succ R]

/-- For fixed streams and initial state, schedules with the same two prefix counts give
identical states, even when their earlier states differ. -/
theorem trajectory_interleavedInputs_eq_of_counts (L : Cslib.FLTS X U) (R : Cslib.FLTS X V)
    (commute : ∀ x u v, L.tr (R.tr x v) u = R.tr (L.tr x u) v)
    (x : X) (left : ℕ → U) (right : ℕ → V) (a b : ℕ → Bool) (n : ℕ)
    (counts : interleavingCounts a n = interleavingCounts b n) :
    trajectory (interleavedSystem L R) x (interleavedInputs a left right) n =
      trajectory (interleavedSystem L R) x (interleavedInputs b left right) n := by
  rw [trajectory_interleavedInputs L R commute, trajectory_interleavedInputs L R commute, counts]

end ControlTheory
