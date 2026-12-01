/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.PeriodicRelativePosition
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Function.Iterate

/-! # Tests for periodic gaps in binary words -/

namespace MetaMathlibExt

private def alternating (i : ℕ) : Bool := decide (i % 2 = 0)

private theorem alternating_false_iff (i : ℕ) : alternating i = false ↔ i % 2 = 1 := by
  simp only [alternating, decide_eq_false_iff_not]
  omega

private theorem alternating_infinite : BothLettersInfinite alternating := by
  rw [bothLettersInfinite_iff]
  constructor
  · refine (Set.infinite_range_of_injective (f := fun n : ℕ => 2 * n) ?_).mono ?_
    · intro a b h
      change 2 * a = 2 * b at h
      omega
    · rintro _ ⟨n, rfl⟩
      change alternating (2 * n) = true
      simp [alternating]
  · refine (Set.infinite_range_of_injective (f := fun n : ℕ => 2 * n + 1) ?_).mono ?_
    · intro a b h
      change 2 * a + 1 = 2 * b + 1 at h
      omega
    · rintro _ ⟨n, rfl⟩
      exact (alternating_false_iff (2 * n + 1)).mpr (by omega)

-- The increasing enumeration `2*k+1` contains all and only the false positions.
private theorem alternating_false_position (k : ℕ) :
    letterPosition alternating false (k + 1) = 2 * k + 1 := by
  have hinf := (bothLettersInfinite_iff.mp alternating_infinite).2
  rw [letterPosition_eq_nth, Nat.add_sub_cancel]
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (fun n => 2 * n + 1)
  · intro i hi
    have h := (alternating_false_iff i).mp hi
    refine ⟨i / 2, fun hf => (hinf hf).elim, ?_⟩
    change 2 * (i / 2) + 1 = i
    omega
  · intro n _
    exact (alternating_false_iff (2 * n + 1)).mpr (by omega)
  · intro a _ b _ h
    change 2 * a + 1 < 2 * b + 1
    omega
  · exact fun hf => (hinf hf).elim

-- Compute the gap side directly: every gap is two, so the index period is one.
example (k : ℕ) :
    letterPosition alternating false (k + 2) - letterPosition alternating false (k + 1) = 2 := by
  rw [alternating_false_position (k + 1), alternating_false_position k]
  omega

-- Compute the word side separately: deleting the one initial true letter gives period two.
example : Function.Periodic ((fun v => deleteFirst v true)^[letterPosition alternating false 1]
    alternating) 2 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, alternating_false_position 0]
  simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_one,
    deleteFirst_of_head (show alternating 0 = true by decide)]
  intro i
  change alternating (i + 2 + 1) = alternating (i + 1)
  rw [Nat.add_right_comm i 2 1]
  simp only [alternating, Nat.add_mod_right]

example
    (h : ∃ q, 0 < q ∧ Function.Periodic
      ((fun v => deleteFirst v true)^[letterPosition alternating false 1] alternating) q) :
    ∃ q, 0 < q ∧ ∀ n, 1 ≤ n →
      letterPosition alternating false (n + q + 1) - letterPosition alternating false (n + q) =
        letterPosition alternating false (n + 1) - letterPosition alternating false n :=
  (letterPosition_diff_periodic_iff_deleteFirst_periodic alternating_infinite).mpr h

end MetaMathlibExt
