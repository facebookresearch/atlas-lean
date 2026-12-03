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
import Mathlib.Tactic.IntervalCases

/-! # Tests for relative position differences and letter gaps of periodic words -/

namespace MetaMathlibExt

-- The repeating block aaabb has counts three and two, so its lcm is six, not five.
private def block : List Bool := [true, true, true, false, false]
private def word (i : ℕ) : Bool := block.getD (i % block.length) false

private theorem word_periodic : Function.Periodic word 5 := by
  intro i
  change block.getD ((i + 5) % 5) false = block.getD (i % 5) false
  rw [Nat.add_mod_right]

private theorem word_infinite : BothLettersInfinite word := by
  apply bothLettersInfinite_iff.mpr
  intro α
  cases α
  · refine (Set.infinite_range_of_injective (f := fun n : ℕ => 5 * n + 3) ?_).mono ?_
    · intro a b h
      change 5 * a + 3 = 5 * b + 3 at h
      omega
    · rintro _ ⟨n, rfl⟩
      have h : (5 * n + 3) % 5 = 3 := by omega
      change block.getD ((5 * n + 3) % 5) false = false
      rw [h]
      decide
  · refine (Set.infinite_range_of_injective (f := fun n : ℕ => 5 * n) ?_).mono ?_
    · intro a b h
      change 5 * a = 5 * b at h
      omega
    · rintro _ ⟨n, rfl⟩
      have h : (5 * n) % 5 = 0 := by omega
      change block.getD (5 * n % 5) false = true
      rw [h]
      decide

private noncomputable def diff (n : ℕ) : ℤ :=
  relativePosition word (n + 1) - relativePosition word n

example : ∃ q : ℕ, 0 < q ∧ ∀ n, 1 ≤ n → diff (n + q) = diff n := by
  apply (relativePosition_diff_periodic_of_periodic word_infinite).1
  exact ⟨5, by decide, word_periodic⟩

example (n : ℕ) (hn : 1 ≤ n) : diff (n + 6) = diff n :=
  (relativePosition_diff_periodic_of_periodic word_infinite).2 block (by decide) (fun _ => rfl) n hn

-- The word's period five is not a period of its relative position differences.
private theorem position_of_count {α : Bool} {n i : ℕ} (hi : word i = α)
    (hc : Nat.count (fun j => word j = α) i = n) : letterPosition word α (n + 1) = i := by
  rw [letterPosition_succ, ← hc, Nat.nth_count hi]

example : diff (1 + 5) ≠ diff 1 := by
  have h₁a : letterPosition word true 1 = 0 := position_of_count (by decide) (by decide)
  have h₂a : letterPosition word true 2 = 1 := position_of_count (by decide) (by decide)
  have h₆a : letterPosition word true 6 = 7 := position_of_count (by decide) (by decide)
  have h₇a : letterPosition word true 7 = 10 := position_of_count (by decide) (by decide)
  have h₁b : letterPosition word false 1 = 3 := position_of_count (by decide) (by decide)
  have h₂b : letterPosition word false 2 = 4 := position_of_count (by decide) (by decide)
  have h₆b : letterPosition word false 6 = 14 := position_of_count (by decide) (by decide)
  have h₇b : letterPosition word false 7 = 18 := position_of_count (by decide) (by decide)
  change relativePosition word 7 - relativePosition word 6 ≠
    relativePosition word 2 - relativePosition word 1
  simp only [relativePosition_eq_sub, h₁a, h₂a, h₆a, h₇a, h₁b, h₂b, h₆b, h₇b]
  decide

-- The word a(ab)ω is not periodic until its leading run aa is deleted.
private def prefixedAlternating (i : ℕ) : Bool := decide (i = 0 ∨ i % 2 = 1)

private theorem prefixedAlternating_eq_false_iff (i : ℕ) :
    prefixedAlternating i = false ↔ 0 < i ∧ i % 2 = 0 := by
  simp only [prefixedAlternating, decide_eq_false_iff_not]
  omega

private theorem prefixedAlternating_infinite : BothLettersInfinite prefixedAlternating := by
  apply bothLettersInfinite_iff.mpr
  intro α
  cases α
  · refine (Set.infinite_range_of_injective (f := fun n : ℕ => 2 * n + 2) ?_).mono ?_
    · intro a b h
      change 2 * a + 2 = 2 * b + 2 at h
      omega
    · rintro _ ⟨n, rfl⟩
      exact (prefixedAlternating_eq_false_iff (2 * n + 2)).mpr (by omega)
  · refine (Set.infinite_range_of_injective (f := fun n : ℕ => 2 * n + 1) ?_).mono ?_
    · intro a b h
      change 2 * a + 1 = 2 * b + 1 at h
      omega
    · rintro _ ⟨n, rfl⟩
      change prefixedAlternating (2 * n + 1) = true
      simp [prefixedAlternating]

example (q : ℕ) (hq : 0 < q) : ¬ Function.Periodic prefixedAlternating q := by
  intro h
  have h₀ : prefixedAlternating q = true := by
    simpa only [Nat.zero_add] using (h 0).trans (by decide : prefixedAlternating 0 = true)
  have h₁ : prefixedAlternating (1 + q) = true := (h 1).trans (by decide)
  simp only [prefixedAlternating, decide_eq_true_eq] at h₀ h₁
  omega

-- The increasing enumeration 2*k+2 contains all and only the false positions.
private theorem letterPosition_prefixedAlternating_false_succ (k : ℕ) :
    letterPosition prefixedAlternating false (k + 1) = 2 * k + 2 := by
  have hinf := bothLettersInfinite_iff.mp prefixedAlternating_infinite false
  rw [letterPosition_succ]
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (fun n => 2 * n + 2)
  · intro i hi
    have h := (prefixedAlternating_eq_false_iff i).mp hi
    refine ⟨i / 2 - 1, fun hf => (hinf hf).elim, ?_⟩
    change 2 * (i / 2 - 1) + 2 = i
    omega
  · intro n _
    exact (prefixedAlternating_eq_false_iff (2 * n + 2)).mpr (by omega)
  · intro a _ b _ h
    change 2 * a + 2 < 2 * b + 2
    omega
  · exact fun hf => (hinf hf).elim

-- Compute the gap side directly: every gap is two, so the occurrence-index period is one.
example (k : ℕ) :
    letterPosition prefixedAlternating false (k + 2) -
      letterPosition prefixedAlternating false (k + 1) = 2 := by
  rw [letterPosition_prefixedAlternating_false_succ (k + 1),
    letterPosition_prefixedAlternating_false_succ k]
  omega

-- Compute the word side independently: deleting the first two letters yields (ba)ω.
private theorem trimmed_periodic : Function.Periodic
    ((fun v => deleteFirst v true)^[letterPosition prefixedAlternating false 1]
      prefixedAlternating) 2 := by
  have hfirst := deleteFirst_of_head (by decide : prefixedAlternating 0 = true)
  have hsecond := deleteFirst_of_head (w := fun i => prefixedAlternating (i + 1))
    (α := true) (by decide)
  rw [show (1 : ℕ) = 0 + 1 from rfl, letterPosition_prefixedAlternating_false_succ 0]
  simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_succ_apply',
    Function.iterate_zero_apply, hfirst, hsecond]
  intro i
  change prefixedAlternating (i + 2 + 1 + 1) = prefixedAlternating (i + 1 + 1)
  simp [prefixedAlternating, show (i + 2 + 1 + 1) % 2 = (i + 1 + 1) % 2 by omega]

example :
    ∃ q, 0 < q ∧ ∀ n, 1 ≤ n →
      letterPosition prefixedAlternating false (n + q + 1) -
        letterPosition prefixedAlternating false (n + q) =
      letterPosition prefixedAlternating false (n + 1) -
        letterPosition prefixedAlternating false n :=
  (letterPosition_diff_periodic_iff_deleteFirst_periodic prefixedAlternating_infinite).mpr
    ⟨2, by decide, trimmed_periodic⟩

-- Each preceding copy of aaabb contributes its full prefix count.
private theorem word_count (α : Bool) (q r : ℕ) :
    Nat.count (fun i => word i = α) (5 * q + r) =
      q * Nat.count (fun i => word i = α) 5 + Nat.count (fun i => word i = α) r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hp (i : ℕ) : word (5 + i) = word i := by rw [Nat.add_comm, word_periodic i]
    rw [show 5 * (q + 1) + r = 5 + (5 * q + r) by omega]
    have hc : Nat.count (fun i => word i = α) (5 + (5 * q + r)) =
        Nat.count (fun i => word i = α) 5 + Nat.count (fun i => word i = α) (5 * q + r) := by
      simp only [Nat.count_add, hp]
    rw [hc, ih, Nat.succ_mul]
    omega

-- Within a block the a's have offsets 0, 1, 2 and the b's have offsets 3, 4.
private theorem word_position_true (r : ℕ) :
    letterPosition word true (r + 1) = 5 * (r / 3) + r % 3 := by
  have step (q j : ℕ) (hj : j < 3) : letterPosition word true (3 * q + j + 1) = 5 * q + j := by
    apply position_of_count
    · have h : word (j + q * 5) = word j := word_periodic.nat_mul q j
      rw [show 5 * q + j = j + q * 5 by omega, h]
      interval_cases j <;> decide
    · rw [word_count true, show Nat.count (fun i => word i = true) 5 = 3 by decide]
      have h : Nat.count (fun i => word i = true) j = j := by interval_cases j <;> decide
      rw [h, Nat.mul_comm q]
  simpa only [Nat.div_add_mod] using step (r / 3) (r % 3) (Nat.mod_lt _ (by decide))

private theorem word_position_false (r : ℕ) :
    letterPosition word false (r + 1) = 5 * (r / 2) + (3 + r % 2) := by
  have step (q j : ℕ) (hj : j < 2) :
      letterPosition word false (2 * q + j + 1) = 5 * q + (3 + j) := by
    apply position_of_count
    · have h : word (3 + j + q * 5) = word (3 + j) := word_periodic.nat_mul q (3 + j)
      rw [show 5 * q + (3 + j) = 3 + j + q * 5 by omega, h]
      interval_cases j <;> decide
    · rw [word_count false, show Nat.count (fun i => word i = false) 5 = 2 by decide]
      have h : Nat.count (fun i => word i = false) (3 + j) = j := by
        interval_cases j <;> decide
      rw [h, Nat.mul_comm q]
  simpa only [Nat.div_add_mod] using step (r / 2) (r % 2) (Nat.mod_lt _ (by decide))

private noncomputable def gap (α : Bool) (n : ℕ) : ℕ :=
  letterPosition word α (n + 1) - letterPosition word α n

-- Verify all three periods without using Lemma 16, including the wraparound gaps of size three.
example : Function.Periodic word 5 ∧
    (∀ n, 1 ≤ n → gap true (n + 3) = gap true n) ∧
    (∀ n, 1 ≤ n → gap false (n + 2) = gap false n) := by
  refine ⟨word_periodic, ?_, ?_⟩
  · intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change letterPosition word true ((r + 3 + 1) + 1) - letterPosition word true (r + 3 + 1) =
      letterPosition word true (r + 1 + 1) - letterPosition word true (r + 1)
    simp only [word_position_true]
    omega
  · intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change letterPosition word false ((r + 2 + 1) + 1) - letterPosition word false (r + 2 + 1) =
      letterPosition word false (r + 1 + 1) - letterPosition word false (r + 1)
    simp only [word_position_false]
    omega

example : (∀ n, 1 ≤ n → gap true (n + 3) = gap true n) ∧
    (∀ n, 1 ≤ n → gap false (n + 2) = gap false n) :=
  (periodic_iff_letterPosition_diff_periodic word_infinite (by decide)).2.2
    block (by decide) (fun _ => rfl)

end MetaMathlibExt
