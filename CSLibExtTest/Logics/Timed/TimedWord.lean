/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Timed.TimedWord
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Timed-word tests

The stamps `n + 1` are admissible in the strict convention. The stamps `⌊n/2⌋ + 1` are
admissible only in the weak convention, and positivity and progress remain mandatory there.
-/

namespace Cslib.Timed

private def strictStamps (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem strictStamps_positive (n : ℕ) : 0 < strictStamps n :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one

private theorem strictStamps_strictMono : StrictMono strictStamps := by
  intro a b hab
  exact add_lt_add_left (Nat.cast_lt.mpr hab) 1

private theorem strictStamps_unbounded (r : ℝ) : ∃ n, r < strictStamps n := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact ⟨n, hn.trans (lt_add_of_pos_right _ zero_lt_one)⟩

private def strictWord : TimedWord Bool :=
  TimedWord.mk (ωSequence.const true)
    (TimeSequence.mk strictStamps strictStamps_positive strictStamps_strictMono strictStamps_unbounded)

private def weakStamps (n : ℕ) : ℝ := strictStamps (n / 2)

private theorem weakStamps_mono : Monotone weakStamps := by
  intro a b hab
  exact strictStamps_strictMono.monotone (Nat.div_le_div_right hab)

private theorem weakStamps_unbounded (r : ℝ) : ∃ n, r < weakStamps n := by
  obtain ⟨n, hn⟩ := strictStamps_unbounded r
  refine ⟨n * 2, ?_⟩
  simpa [weakStamps] using hn

private def weakWord : TimedWord Bool false :=
  TimedWord.mk (ωSequence.const true)
    (TimeSequence.mk weakStamps (fun n => strictStamps_positive (n / 2))
      weakStamps_mono weakStamps_unbounded)

example : ¬ ∃ t : TimeSequence true, t.stamp = weakStamps := by
  rintro ⟨t, ht⟩
  have ho : StrictMono t.stamp := t.ordered
  have h := ho (show 0 < 1 from Nat.zero_lt_one)
  rw [ht] at h
  exact (lt_irrefl (weakStamps 0)) h

-- Even weak sequences may not start at zero or eventually stop progressing.
example : ¬ ∃ t : TimeSequence false, t.stamp = fun (n : ℕ) => (n : ℝ) := by
  rintro ⟨t, ht⟩
  have h := t.positive 0
  rw [ht] at h
  simp at h

private noncomputable def boundedStamps (n : ℕ) : ℝ := 2 - 1 / strictStamps n

-- Positivity and strict increase alone do not ensure progress.
example : (∀ n, 0 < boundedStamps n) ∧ StrictMono boundedStamps ∧
    ¬ (∃ t : TimeSequence true, t.stamp = boundedStamps) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hdenom : (1 : ℝ) ≤ strictStamps n := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hrecip := one_div_le_one_div_of_le zero_lt_one hdenom
    rw [div_one] at hrecip
    exact sub_pos.mpr (hrecip.trans_lt one_lt_two)
  · intro i j hij
    exact sub_lt_sub_left
      (one_div_lt_one_div_of_lt (strictStamps_positive i) (strictStamps_strictMono hij)) 2
  · rintro ⟨t, ht⟩
    obtain ⟨n, hn⟩ := t.unbounded 2
    rw [ht] at hn
    exact (sub_lt_self (2 : ℝ) (one_div_pos.mpr (strictStamps_positive n))).not_gt hn

example : ¬ ∃ t : TimeSequence false, t.stamp = fun _ => 1 := by
  rintro ⟨t, ht⟩
  obtain ⟨n, hn⟩ := t.unbounded 1
  rw [ht] at hn
  exact (lt_irrefl (1 : ℝ)) hn

-- A projection must accept an actual timing witness, not require all possible timings.
example : strictWord.letters ∈ untime {strictWord} :=
  mem_untime_iff.mpr ⟨strictWord, rfl, rfl⟩

example : weakWord.letters ∈ untime {weakWord} :=
  mem_untime_iff.mpr ⟨weakWord, rfl, rfl⟩

example : ωSequence.const false ∉ untime {strictWord} := by
  intro h
  obtain ⟨t, ht, he⟩ := mem_untime_iff.mp h
  obtain rfl := Set.mem_singleton_iff.mp ht
  have hletter := congrArg (fun w : ωSequence Bool => w 0) he
  change true = false at hletter
  contradiction

example : strictWord.letters ∉ untime (∅ : Set (TimedWord Bool)) := by
  intro h
  obtain ⟨_, ht, _⟩ := mem_untime_iff.mp h
  exact ht

end Cslib.Timed
